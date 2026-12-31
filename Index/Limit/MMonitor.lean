import Index.Limit.Arena
import Index.Lineage

/-! A deterministic Muller monitor. For each mask we collect occurrences
since the last completion of that mask. The largest score seen infinitely
often is the score of the recurrent mask. Its low bit tests acceptance.
Listing lengths serve as cardinalities with strictly positive weights. -/

namespace Index.Limit.Monitor
open Round

variable (F : Arena)
abbrev Mask := F.Sym → Bool
abbrev Seen := Mask F → Mask F
abbrev State := Seen F × Mask F

def symbols : Listing F.Sym := F.vertices.prod (F.moves.prod F.dirs)

def symEq : DecidableEq F.Sym :=
  letI := F.eq
  letI := F.eqU
  letI := F.eqD
  inferInstanceAs (DecidableEq (F.V × F.U × F.D))

local instance : DecidableEq F.Sym := symEq F
local instance : DecidableEq (Mask F) := (symbols F).decFunc

def masks : Listing (Mask F) := (symbols F).func .bool

def states : Listing (State F) := ((masks F).func (masks F)).prod (masks F)

def stateEq : DecidableEq (State F) :=
  letI := (masks F).decFunc (Y := Mask F)
  inferInstanceAs (DecidableEq (Seen F × Mask F))

def empty : Mask F := fun _ => false
def start : State F := (fun _ => empty F,empty F)

def score (m : Mask F) : Nat :=
  2 * ((symbols F).elems.filter m).length + (if F.acc m then 0 else 1)

def done (q : Seen F) (a : F.Sym) (m : Mask F) : Bool :=
  (symbols F).elems.all fun e => !m e || q m e || decide (a = e)

def record (q : Seen F) (a : F.Sym) : Seen F :=
  fun m e => if done F q a m then false else q m e || decide (a=e)

def best (q : Seen F) (a : F.Sym) : List (Mask F) → Mask F
  | [] => empty F
  | m :: ms =>
    let b := best q a ms
    if done F q a m ∧ score F b < score F m then m else b

def step (s : State F) (a : F.Sym) : State F :=
  (record F s.1 a,best F s.1 a (masks F).elems)

def pr (s : State F) : Nat := score F s.2

variable {F}

theorem score_even (m : Mask F) : score F m % 2 = 0 ↔ F.acc m := by
  unfold score; cases F.acc m <;> simp <;> omega

theorem score_mono {m n : Mask F} (le : ∀ a, m a → n a) : score F m ≤ score F n := by
  by_cases eq : m = n
  · rw [eq]; exact Nat.le_refl _
  have sub : ((symbols F).elems.filter m).Sublist ((symbols F).elems.filter n) := by
    have comp : (fun a => m a && n a) = m := by
      funext a
      by_cases h : m a
      · simp [h,le a h]
      simp [h]
    have s := List.filter_sublist (p := m) (l := (symbols F).elems.filter n)
    rwa [List.filter_filter,comp] at s
  have lt : ((symbols F).elems.filter m).length < ((symbols F).elems.filter n).length := by
    apply Nat.lt_of_le_of_ne sub.length_le
    intro e
    have same := sub.eq_of_length e
    apply eq
    funext a
    apply Bool.eq_iff_iff.mpr
    refine ⟨le a,fun h => ?_⟩
    have mem : a ∈ (symbols F).elems.filter n :=
      List.mem_filter.mpr ⟨(symbols F).covers a,h⟩
    rw [← same] at mem
    exact (List.mem_filter.mp mem).2
  unfold score
  split <;> split <;> omega

theorem done_iff {q : Seen F} {a : F.Sym} {m : Mask F} :
    done F q a m ↔ ∀ e, m e → q m e ∨ a = e := by
  simp only [done,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · intro h e me
    simpa [me] using h e ((symbols F).covers e)
  intro h e _
  by_cases me : m e
  · simpa [me] using h e me
  simp [me]

theorem best_done (q : Seen F) (a : F.Sym) (ms : List (Mask F)) :
    done F q a (best F q a ms) := by
  induction ms with
  | nil => exact done_iff.mpr (by simp [best,empty])
  | cons m ms ih =>
    rw [best]
    dsimp only
    split
    · rename_i yes; exact yes.1
    exact ih

theorem done_le (q : Seen F) (a : F.Sym) (ms : List (Mask F)) (m : Mask F)
    (mem : m ∈ ms) (h : done F q a m) : score F m ≤ score F (best F q a ms) := by
  induction ms with
  | nil => simp at mem
  | cons n ms ih =>
    rw [best]
    dsimp only
    rcases List.mem_cons.mp mem with rfl|g
    · split
      · exact Nat.le_refl _
      rename_i no
      exact Nat.le_of_not_gt (fun lt => no ⟨h,lt⟩)
    have le := ih g
    split
    · rename_i cond
      exact Nat.le_trans le (Nat.le_of_lt cond.2)
    exact le

variable {s : Nat → State F} {a : Nat → F.Sym}
variable (run : ∀ i, s (i+1) = step F (s i) (a i))

include run

/-- After a completion, any letter needed at the next completion
occurs strictly after the reset. -/
theorem recurrent_of_done (m : Mask F)
    (inf : Often (fun i => done F (s i).1 (a i) m)) :
    ∀ e, m e → Often (fun i => a i = e) := by
  intro e me n
  obtain ⟨i,hi,di⟩ := inf n
  obtain ⟨j,hj,dj⟩ := inf (i+1)
  apply Classical.byContradiction
  intro no
  have miss (t : Nat) (ht : n ≤ t) : a t ≠ e := fun g => no ⟨t,ht,g⟩
  have clear (t : Nat) (after : i+1 ≤ t) : (s t).1 m e = false := by
    induction after with
    | refl => rw [run]; simp [step,record,di]
    | @step t ht ih =>
      change i+1 ≤ t at ht
      rw [run]
      simp [step,record,ih,miss t (by omega)]
  rcases done_iff.mp dj e me with seen|eq
  · rw [clear j hj] at seen
    contradiction
  exact miss j (by omega) eq

theorem done_of_recurrent (m : Mask F) (inf : ∀ e, m e → Often (fun i => a i = e)) :
    Often (fun i => done F (s i).1 (a i) m) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨n,never⟩ := not_often no
  have misses : Often (fun i => ∃ e ∈ (symbols F).elems, m e = true ∧ (s i).1 m e = false) := by
    intro N
    let j := max N n
    refine ⟨j,Nat.le_max_left ..,?_⟩
    apply Classical.byContradiction
    intro h
    apply never j (Nat.le_max_right ..)
    apply done_iff.mpr
    intro e me
    left
    cases he : (s j).1 m e
    · exact False.elim (h ⟨e,(symbols F).covers e,me,he⟩)
    rfl
  obtain ⟨e,_,many⟩ := Selection.often_finite (xs := (symbols F).elems)
    (p := fun e i => m e = true ∧ (s i).1 m e = false) misses
  obtain ⟨_,_,me,_⟩ := many 0
  obtain ⟨i,hi,eq⟩ := inf e me n
  have seen (t : Nat) (ht : i+1 ≤ t) : (s t).1 m e = true := by
    induction ht with
    | refl => rw [run]; simp only [step,record,ite_eq_right (never i hi)]; simp [eq]
    | @step t ht ih =>
      change i+1 ≤ t at ht
      rw [run]
      simp only [step,record,ite_eq_right (never t (by omega)),ih,Bool.true_or]
  obtain ⟨j,hj,_,miss⟩ := many (i+1)
  rw [seen j hj] at miss
  contradiction

theorem maximal (m : Mask F) (mask : ∀ e, m e ↔ Often (fun i => a i = e)) :
    Often (fun i => pr F (s i) = score F m) ∧
      Eventually (fun i => pr F (s i) ≤ score F m) := by
  have ub : Eventually (fun i => pr F (s (i+1)) ≤ score F m) := by
    have no : ¬Often (fun i => score F m < pr F (s (i+1))) := by
      intro h
      obtain ⟨x,_,often⟩ := Selection.often_finite (xs := (masks F).elems)
        (p := fun x i => (s (i+1)).2 = x ∧ score F m < score F x) (by
          intro N
          obtain ⟨i,hi,e⟩ := h N
          exact ⟨i,hi,_,(masks F).covers _,rfl,e⟩)
      have completes : Often (fun i => done F (s i).1 (a i) x) := by
        intro N
        obtain ⟨i,hi,eq,_⟩ := often N
        refine ⟨i,hi,?_⟩
        rw [← eq,run]
        exact best_done _ _ _
      have le : score F x ≤ score F m := score_mono (fun e he =>
        (mask e).mpr (recurrent_of_done run x completes e he))
      obtain ⟨_,_,_,lt⟩ := often 0
      omega
    obtain ⟨N,h⟩ := not_often no
    exact ⟨N,fun i hi => Nat.le_of_not_gt (h i hi)⟩
  obtain ⟨n,cap⟩ := ub
  constructor
  · intro N
    obtain ⟨i,hi,h⟩ := done_of_recurrent run m (fun e => (mask e).mp) (max N n)
    refine ⟨i+1,by omega,Nat.le_antisymm (cap i (by omega)) ?_⟩
    rw [run]
    exact done_le _ _ _ _ ((masks F).covers m) h
  · refine ⟨n+1,?_⟩
    intro i hi
    cases i with
    | zero => omega
    | succ i => exact cap i (by omega)

theorem maxEven_iff (m : Mask F) (mask : ∀ e, m e ↔ Often (fun i => a i = e)) :
    MaxEven (fun i => pr F (s i)) ↔ F.acc m := by
  obtain ⟨often,n,cap⟩ := maximal run m mask
  rw [← score_even]
  constructor
  · rintro ⟨d,hd,h,N,bound⟩
    obtain ⟨i,hi,eq⟩ := h n
    obtain ⟨j,hj,eq'⟩ := often N
    have c := cap i hi
    have b : pr F (s j) ≤ d := bound j hj
    change pr F (s i) = d at eq
    have : score F m = d := by omega
    rwa [this]
  · exact fun even => ⟨_,even,often,n,cap⟩

end Index.Limit.Monitor
