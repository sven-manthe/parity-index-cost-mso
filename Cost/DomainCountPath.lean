import Cost.DomainCountCut

/-! A path in an input tree with a whole fixed tree at each side exit.
The same representation serves to assemble (and decompose) accepting
runs, including arbitrary nondeterministic runs. -/
namespace Index.Domain.Count
open Factor Round
open Factor.Odd (pref pref_succ pref_add)
variable {l : Nat} {α : Type}

structure Frame (α : Type) where
  label : α
  dir : Bool
  side : Addr → α

abbrev Layer (l : Nat) := Frame (Fin l)
def drop {α : Type} (x : Nat → α) (k : Nat) := fun i => x (k+i)

@[simp] theorem drop_zero (x : Nat → α) : drop x 0 = x := by funext i; simp [drop]
@[simp] theorem drop_drop (x : Nat → α) (m n : Nat) :
    drop (drop x m) n = drop x (m+n) := by funext i; simp [drop,Nat.add_assoc]

def roll (f : Nat → Frame α) : Addr → α
  | [] => (f 0).label
  | d::u => if d = (f 0).dir then roll (drop f 1) u else (f 0).side u

def dirs (f : Nat → Frame α) (i : Nat) := (f i).dir

theorem roll_pref (f : Nat → Frame α) (n : Nat) :
    below (roll f) (pref (dirs f) n) = roll (drop f n) := by
  induction n with
  | zero => rw [drop_zero]; rfl
  | succ n ih =>
    rw [pref_succ,below_append,ih]
    funext u
    change roll (drop f n) (dirs f n::u) = _
    simp [roll,dirs,show drop f n 0 = f n from rfl]

theorem roll_label (f : Nat → Frame α) (n : Nat) :
    roll f (pref (dirs f) n) = (f n).label := by
  simpa [below,roll,drop] using congrFun (roll_pref f n) []

theorem roll_side (f : Nat → Frame α) (n : Nat) :
    below (roll f) (pref (dirs f) n ++ [!dirs f n]) = (f n).side := by
  rw [below_append,roll_pref]
  funext u
  change roll (drop f n) ((!dirs f n)::u) = _
  simp [roll,dirs,show drop f n 0 = f n from rfl]

def frames (t : Addr → α) (d : Word.Ray) (i : Nat) : Frame α :=
  ⟨t (pref d i),d i,below t (pref d i ++ [!d i])⟩

theorem frames_drop (t : Addr → α) (d : Word.Ray) (n : Nat) :
    drop (frames t d) n = frames (below t (pref d n)) (drop d n) := by
  funext i
  simp only [drop,frames,pref_add,List.append_assoc,below_append,below]
  rfl

theorem roll_frames (t : Addr → α) (d : Word.Ray) : roll (frames t d) = t := by
  funext u
  induction u generalizing t d with
  | nil => rfl
  | cons b u ih =>
    rw [roll,frames_drop]
    by_cases h : b = d 0
    · subst b
      rw [ite_eq_left (show d 0 = (frames t d 0).dir by rfl),ih]
      rfl
    · have e : b = !d 0 := by cases b <;> cases a : d 0 <;> simp_all
      rw [ite_eq_right (show b ≠ (frames t d 0).dir from h),e]
      rfl

theorem roll_split (f : Nat → Frame α) (u : Addr) :
    (∃ i, u = pref (dirs f) i) ∨ ∃ i v, u = pref (dirs f) i ++ [!dirs f i] ++ v := by
  induction u using Labeling.snocInd with
  | nil => exact .inl ⟨0,rfl⟩
  | snoc u d ih =>
    rcases ih with ⟨i,rfl⟩|⟨i,v,rfl⟩
    · by_cases eq : d = dirs f i
      · exact .inl ⟨i+1,by rw [eq,pref_succ]⟩
      · have : d = !dirs f i := by cases d <;> cases a : dirs f i <;> simp_all
        exact .inr ⟨i,[],by rw [this,List.append_nil]⟩
    · exact .inr ⟨i,v++[d],List.append_assoc ..⟩

theorem max_tail (p : Nat → Nat) (k : Nat) : MaxEven (drop p k) ↔ MaxEven p := by
  constructor
  · rintro ⟨e,par,often,N,bound⟩
    refine ⟨e,par,?_,k+N,fun i hi => ?_⟩
    · intro n
      obtain ⟨i,hi,hit⟩ := often n
      exact ⟨k+i,by omega,hit⟩
    · simpa [drop,show k+(i-k)=i by omega] using bound (i-k) (by omega)
  · rintro ⟨e,par,often,N,bound⟩
    refine ⟨e,par,?_,N,fun i hi => bound _ (by omega)⟩
    intro n
    obtain ⟨i,hi,hit⟩ := often (k+n)
    exact ⟨i-k,by omega,by simpa [drop,show k+(i-k)=i by omega] using hit⟩

theorem roll_fair (f : Nat → Frame α) (p : α → Nat)
    (main : MaxEven (fun i => p (f i).label))
    (other : ∀ i (d : Word.Ray), MaxEven (fun j => p ((f i).side (pref d j))))
    (d : Word.Ray) :
    MaxEven (fun i => p (roll f (pref d i))) := by
  by_cases same : d = dirs f
  · subst d
    simpa only [roll_label]
  have ex : ∃ i, d i ≠ dirs f i := Classical.byContradiction fun h =>
    same (funext fun i => Classical.byContradiction fun e => h ⟨i,e⟩)
  obtain ⟨i,ne,first⟩ := least_nat ex
  have eq : pref d i = pref (dirs f) i := List.map_congr_left fun j hj =>
    Classical.byContradiction fun a => Nat.not_le_of_lt (List.mem_range.mp hj) (first j a)
  have diff : d i = !dirs f i := by cases x : d i <;> cases y : dirs f i <;> simp_all
  apply (max_tail _ (i+1)).mp
  have exit (j) : roll f (pref d (i+1+j)) = (f i).side (pref (drop d (i+1)) j) := by
    rw [pref_add,pref_succ,eq,diff]
    exact congrFun (roll_side f i) _
  change MaxEven (fun j => p (roll f (pref d (i+1+j))))
  simp only [exit]
  exact other i _

variable (P : Aut l)

def Step (q : P.Q) (x : Layer l) (r : P.Q) : Prop :=
  ∃ z, P.delta x.label q (if x.dir then z else r) (if x.dir then r else z) ∧
    (fromState P z).accepts x.side

theorem step_along {t : InputTree l} {ρ : P.Assignment} (ok : P.Accepting t ρ)
    (d : Word.Ray) (i : Nat) :
    Step P (ρ (pref d i)) (frames t d i) (ρ (pref d (i+1))) := by
  refine ⟨_,?_,⟨_,subtree P ok (pref d i ++ [!d i])⟩⟩
  rw [pref_succ]
  cases h : d i <;> simp [frames,h] <;> exact ok.1.2 _

theorem roll_run (f : Nat → Layer l) (q : Nat → P.Q)
    (steps : ∀ i, Step P (q i) (f i) (q (i+1)))
    (fair : MaxEven (fun i => P.priority (q i))) :
    (fromState P (q 0)).accepts (roll f) := by
  obtain ⟨z,h⟩ := Classical.axiomOfChoice steps
  obtain ⟨ρ,k⟩ := Classical.axiomOfChoice (fun i => (h i).2)
  let r (i : Nat) : Frame P.Q := ⟨q i,(f i).dir,ρ i⟩
  refine ⟨(roll r : P.Assignment),⟨by simp [fromState,roll,r],?_⟩,roll_fair r P.priority fair (fun i => (k i).2)⟩
  change ∀ u, P.delta (roll f u) (roll r u) (roll r (u++[false])) (roll r (u++[true]))
  intro u
  rcases roll_split f u with ⟨i,rfl⟩|⟨i,v,rfl⟩
  · have forward : roll r (pref (dirs f) i ++ [dirs f i]) = q (i+1) := by
      rw [← pref_succ]; exact roll_label r _
    have side : roll r (pref (dirs f) i ++ [!dirs f i]) = z i := by
      have a := (congrFun (roll_side r i) []).trans (root_state P (k i))
      simp only [below,List.append_nil] at a
      exact a
    have state : roll r (pref (dirs f) i) = q i := roll_label r _
    have legal := (h i).1
    change P.delta _ _ _ _
    rw [roll_label,state]
    cases e : dirs f i <;> simp only [e,Bool.not_false,Bool.not_true] at forward side <;>
      rw [forward,side] <;> simpa [show (f i).dir = _ from e] using legal
  · have eq (w) : roll r (pref (dirs f) i ++ [!dirs f i] ++ w) = ρ i w := congrFun (roll_side r i) w
    change P.delta _ _ _ _
    rw [List.append_assoc _ v [false],List.append_assoc _ v [true],eq,eq,eq ]
    rw [show roll f (pref (dirs f) i ++ [!dirs f i] ++ v) = (f i).side v from congrFun (roll_side f i) v]
    exact (k i).1.2 v

end Index.Domain.Count
