import Cost.Projection
import Index.FiniteTrees

/-! Regularity of a fixed strict S threshold. The compiled state keeps
the saturated counter values and the actual incoming priority. -/
namespace Cost.Projection.Threshold
open Index Index.Factor Index.Round
variable {l : Nat} (T : TreeTable l) (k : Nat)

def clip (n : Nat) : Fin (k+2) := ⟨min n (k+1),by have := Nat.min_le_right n (k+1); omega⟩

theorem clip_ge (n : Nat) : (clip k n).val > k ↔ n > k := by
  change k < min n (k+1) ↔ _
  omega

def satStep (o : SOp) (n : Fin (k+2)) : Fin (k+2) := clip k (Sharp.advance o n.val)

@[simp] theorem clip_step (o : SOp) (n : Nat) :
    satStep k o (clip k n) = clip k (Sharp.advance o n) := by
  apply Fin.ext
  cases o <;> simp only [satStep,clip,Sharp.advance] <;> omega

abbrev Incoming := Fin T.states × Fin l × Fin T.moves × Bool

abbrev State := Fin T.states × (Fin T.counters → Fin (k+2)) × Option (Incoming T)

def states : Listing (State T k) :=
  let event := (Listing.fin T.states).prod
    ((Listing.fin l).prod ((Listing.fin T.moves).prod .bool))
  (Listing.fin T.states).prod ((Listing.arr T.counters (.fin (k+2))).prod event.option)

instance : DecidableEq (State T k) :=
  letI countersEq : DecidableEq (Fin T.counters → Fin (k+2)) := (Listing.fin _).decFunc
  letI : DecidableEq (Incoming T) :=
    inferInstanceAs (DecidableEq (Fin T.states × Fin l × Fin T.moves × Bool))
  letI : DecidableEq ((Fin T.counters → Fin (k+2)) × Option (Incoming T)) :=
    @instDecidableEqProd _ _ countersEq inferInstance
  inferInstanceAs (DecidableEq (Fin T.states × (Fin T.counters → Fin (k+2)) × Option (Incoming T)))

def start : State T k := (T.start,fun _ => clip k 0,none)

def step (q : State T k) (x : Fin l) (m : Fin T.moves) (d : Bool) : State T k :=
  (T.next q.1 x m d,fun c => satStep k (T.action q.1 x m d c) (q.2.1 c),some (q.1,x,m,d))

def check (q : State T k) (x : Fin l) (m : Fin T.moves) (d : Bool) : Bool :=
  T.legal q.1 x m d &&
    !(Sharp.B.test _ (.fin _) (fun c =>
      decide (T.action q.1 x m d c = .checkReset ∧ (q.2.1 c).val ≤ k)))

theorem check_iff {q : State T k} {x : Fin l} {m : Fin T.moves} {d : Bool} :
    check T k q x m d = true ↔ T.legal q.1 x m d = true ∧
      ∀ c, T.action q.1 x m d c = .checkReset → k < (q.2.1 c).val := by
  simp [check,Sharp.B.test,Listing.fin,not_and,Nat.not_le]

def priority (q : State T k) : Nat :=
  match q.2.2 with
  | none => 0
  | some (s,x,m,d) => T.priority s x m d

def trans (x : Fin l) (q a b : State T k) : Bool :=
  Sharp.B.test _ (.fin _) (fun m => check T k q x m false && check T k q x m true &&
    decide (a = step T k q x m false ∧ b = step T k q x m true))

theorem trans_iff {x : Fin l} {q a b : State T k} :
    trans T k x q a b = true ↔ ∃ m,
      check T k q x m false = true ∧ check T k q x m true = true ∧
      a = step T k q x m false ∧ b = step T k q x m true := by
  simp only [trans,Sharp.B.test,List.any_eq_true,Listing.fin,List.mem_finRange,true_and,
    Bool.and_eq_true]
  apply exists_congr
  intro m
  rw [and_assoc]
  exact and_congr_right (fun _ => and_congr_right (fun _ => decide_eq_true_iff))

/-- Numerical ordinary parity automaton for the words of the
tree language with an accepting run strictly above k. -/
abbrev aut : Aut l where
  states := (states T k).elems.length
  initial := fun q => decide ((states T k).read q = start T k)
  priority := fun q => priority T k ((states T k).read q)
  delta := fun x q a b => trans T k x ((states T k).read q) ((states T k).read a) ((states T k).read b)

theorem shift_maxEven (p q : Nat → Nat) (eq : ∀ i, p (i+1) = q i) :
    MaxEven p ↔ MaxEven q := by
  constructor
  · rintro ⟨a,even,rec,n,cap⟩
    refine ⟨a,even,?_,n,fun i hi => by rw [← eq]; exact cap (i+1) (by omega)⟩
    intro m
    obtain ⟨i,hi,he⟩ := rec (m+1)
    exact ⟨i-1,by omega,by rw [← eq,show i-1+1 = i by omega]; exact he⟩
  · rintro ⟨a,even,rec,n,cap⟩
    refine ⟨a,even,?_,n+1,fun i hi => ?_⟩
    · intro m
      obtain ⟨i,hi,he⟩ := rec m
      exact ⟨i+1,by omega,by rwa [eq]⟩
    · rw [show i = (i-1)+1 by omega,eq]
      exact cap (i-1) (by omega)

variable {T k}
variable {t : InputTree l} {moves : List Bool → Fin T.moves}
variable {z : List Bool → State T k}

/-- Each branch of a local realization has the original underlying
states and the saturated values of the original counters. -/
theorem follows (initial : z [] = start T k)
    (edges : ∀ a d, z (a ++ [d]) = step T k (z a) (t a) (moves a) d)
    (δ : Nat → Bool) (n : Nat) :
    let a := Odd.pref δ
    let q := T.machine.rayState t moves δ
    (z (a n)).1 = q n ∧ ∀ c,
      (z (a n)).2.1 c = clip k (sCount (fun i =>
        T.action (q i) (t (a i)) (moves (a i)) (δ i) c) n) := by
  dsimp only
  induction n with
  | zero =>
    change (z []).1 = T.start ∧ _
    rw [initial]
    refine ⟨rfl,fun c => ?_⟩
    change (z []).2.1 c = clip k 0
    rw [initial]
    rfl
  | succ n ih =>
    rw [Odd.pref_succ,edges]
    refine ⟨?_,fun c => ?_⟩
    · change T.next (z (Odd.pref δ n)).1 (t (Odd.pref δ n)) (moves (Odd.pref δ n)) (δ n) =
        T.next (T.machine.rayState t moves δ n) (t (Odd.pref δ n)) (moves (Odd.pref δ n)) (δ n)
      rw [ih.1]
    · change satStep k (T.action (z (Odd.pref δ n)).1 (t (Odd.pref δ n))
        (moves (Odd.pref δ n)) (δ n) c) ((z (Odd.pref δ n)).2.1 c) = _
      rw [ih.1,ih.2 c,clip_step,Sharp.Trans.sCount_step]

private theorem priorities_along
    (edges : ∀ a d, z (a ++ [d]) = step T k (z a) (t a) (moves a) d)
    (δ : Nat → Bool) (i : Nat) :
    priority T k (z (Odd.pref δ (i+1))) =
      T.priority (z (Odd.pref δ i)).1 (t (Odd.pref δ i)) (moves (Odd.pref δ i)) (δ i) := by
  rw [Odd.pref_succ,edges]
  rfl

theorem ray_iff (initial : z [] = start T k)
    (edges : ∀ a d, z (a ++ [d]) = step T k (z a) (t a) (moves a) d)
    (δ : Nat → Bool) :
    T.machine.rayHigh t moves δ k ↔
      (∀ i, check T k (z (Odd.pref δ i)) (t (Odd.pref δ i)) (moves (Odd.pref δ i)) (δ i) = true) ∧
      MaxEven (fun i => priority T k (z (Odd.pref δ i))) := by
  have eq (i : Nat) := follows initial edges δ i
  have pr : MaxEven (fun i => priority T k (z (Odd.pref δ i))) ↔
      MaxEven (fun i => T.priority (T.machine.rayState t moves δ i)
        (t (Odd.pref δ i)) (moves (Odd.pref δ i)) (δ i)) :=
    shift_maxEven _ _ (fun i => (priorities_along edges δ i).trans (by rw [(eq i).1]))
  constructor
  · rintro ⟨legal,even,checked⟩
    refine ⟨fun i => (check_iff T k).mpr ⟨?_,?_⟩,pr.mpr even⟩
    · rw [(eq i).1]
      exact legal i
    · intro c h
      rw [(eq i).1] at h
      rw [(eq i).2 c]
      exact (clip_ge k _).mpr (checked c i h)
  · rintro ⟨good,even⟩
    refine ⟨fun i => ?_,pr.mp even,fun c i h => ?_⟩
    · have h := ((check_iff T k).mp (good i)).1
      rwa [(eq i).1] at h
    · have h' := ((check_iff T k).mp (good i)).2 c (by rwa [(eq i).1])
      rw [(eq i).2 c] at h'
      exact (clip_ge k _).mp h'

private theorem address_edge (a : List Bool) (d : Bool) :
    ∃ δ : Nat → Bool, Odd.pref δ a.length = a ∧ δ a.length = d := by
  let δ : Nat → Bool := fun i => a[i]?.getD d
  refine ⟨δ,?_,by simp [δ]⟩
  apply List.ext_getElem (by simp [Odd.pref])
  intro i _ hi
  simp [Odd.pref,δ,List.getElem?_eq_getElem hi]

private def reverseRun (t : InputTree l) (moves : List Bool → Fin T.moves) :
    List Bool → State T k
  | [] => start T k
  | d :: a => step T k (reverseRun t moves a) (t a.reverse) (moves a.reverse) d

private theorem reverseRun_edges (t : InputTree l) (moves : List Bool → Fin T.moves)
    (a : List Bool) (d : Bool) :
    reverseRun (k := k) t moves (a ++ [d]).reverse =
      step T k (reverseRun t moves a.reverse) (t a) (moves a) d := by
  simp [reverseRun,List.reverse_append]

theorem aut_iff : (aut T k).accepts t ↔ T.machine.high t k := by
  constructor
  · rintro ⟨ρ,⟨init,transition⟩,even⟩
    let z := fun a => (states T k).read (ρ a)
    have initial : z [] = start T k := of_decide_eq_true init
    have choices (a : List Bool) :
        ∃ m, (∀ d, check T k (z a) (t a) m d = true) ∧
          ∀ d, z (a ++ [d]) = step T k (z a) (t a) m d := by
      obtain ⟨m,left,right,lstep,rstep⟩ := (trans_iff T k).mp (transition a)
      exact ⟨m,fun d => by cases d; exact left; exact right,
        fun d => by cases d; exact lstep; exact rstep⟩
    obtain ⟨moves,ok⟩ := Classical.axiomOfChoice choices
    exact ⟨moves,fun δ => (ray_iff initial (fun a => (ok a).2) δ).mpr
      ⟨fun i => (ok (Odd.pref δ i)).1 (δ i),even δ⟩⟩
  · rintro ⟨moves,high⟩
    let z (a : List Bool) := reverseRun (k := k) t moves a.reverse
    let ρ (a : List Bool) := (states T k).code (z a)
    have reads (a : List Bool) : (states T k).read (ρ a) = z a := Listing.read_code _ _
    have initial : z [] = start T k := rfl
    have edges (a : List Bool) (d : Bool) : z (a ++ [d]) =
        step T k (z a) (t a) (moves a) d := reverseRun_edges t moves a d
    have good (δ : Nat → Bool) := (ray_iff initial edges δ).mp (high δ)
    have checkAll (a : List Bool) (d : Bool) : check T k (z a) (t a) (moves a) d = true := by
      obtain ⟨δ,addr,dir⟩ := address_edge a d
      have h := (good δ).1 a.length
      rwa [addr,dir] at h
    refine ⟨ρ,⟨?_,?_⟩,fun δ => ?_⟩
    · change decide ((states T k).read (ρ []) = start T k) = true
      simp only [reads,initial,decide_true]
    · intro a
      change trans T k (t a) ((states T k).read (ρ a)) ((states T k).read (ρ (a ++ [false])))
        ((states T k).read (ρ (a ++ [true]))) = true
      simp only [reads]
      exact (trans_iff T k).mpr ⟨moves a,checkAll a false,checkAll a true,edges a false,edges a true⟩
    · change MaxEven (fun i => priority T k ((states T k).read (ρ (Odd.pref δ i))))
      simp only [reads]
      exact (good δ).2

def compile (S : STree l) (k : Nat) : Aut l := aut S.tabulate k

theorem compile_iff (S : STree l) (k : Nat) (t : InputTree l) :
    (compile S k).accepts t ↔ S.high t k :=
  aut_iff.trans (S.tabulate_iff t k)

end Cost.Projection.Threshold
