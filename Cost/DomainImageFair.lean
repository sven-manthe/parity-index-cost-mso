import Cost.GuardPath
import Cost.DomainImageRoutes

/-! Synchronize branches at the actual call sites. Directions, both
arm lengths and the common stem may all change with the source letter. -/
namespace Index.Domain.Encoding.Image
open Factor
open Factor.Odd (pref pref_succ)
variable {l k n : Nat} {M : Map k l} {A : Aut k} {s : InputTree k}
  {ρ : A.Assignment} {r : Family l A.states} {δ γ : Word.Ray}

def loc (M : Map k l) (s : InputTree k) (δ : Word.Ray) : Nat → Addr
  | 0 => []
  | i+1 => loc M s δ i ++ path (M.frame (s (pref δ i))) (δ i)

def cuts (M : Map k l) (s : InputTree k) (δ : Word.Ray) : Stretch where
  cut i := (loc M s δ i).length
  step i := by
    rw [loc,List.length_append]
    exact Nat.lt_add_of_pos_right (path_pos ..)

def Ongoing (M : Map k l) (s : InputTree k) (δ : Word.Ray) :=
  ∀ i, stop M (s (pref δ i)) = none

theorem extend_path (M : Map k l) (s : InputTree k) (δ : Word.Ray) :
    ∃ γ, ∀ i, Visits γ (loc M s δ i) := by
  apply Cost.Projection.Guard.nested
  intro i
  rw [loc]
  generalize e : path _ _ = w
  have pos := path_pos (M.frame (s (pref δ i))) (δ i)
  rw [e] at pos
  cases w with
  | nil => contradiction
  | cons d w => exact ⟨d,w,rfl⟩

theorem enter (e : Aligned M s ρ r) {u v : Addr} (atU : sub (r []) v = r u)
    (live : stop M (s u) = none) (d : Bool) :
    sub (r []) (v ++ path (M.frame (s u)) d) = r (u++[d]) := by
  rw [sub_append,atU,e u,expand,live]
  exact sub_path _ _ _ _

theorem marked (e : Aligned M s ρ r) (live : Ongoing M s δ) (i : Nat) :
    sub (r []) (loc M s δ i) = r (pref δ i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [loc,pref_succ]
    exact enter e ih (live i) _

theorem peaks (e : Aligned M s ρ r) {u v : Addr} (atU : sub (r []) v = r u)
    (live : stop M (s u) = none) (d : Bool) :
    OnPath (pr A (r [])) v (path (M.frame (s u)) d) (A.priority (ρ u)) := by
  let F := M.frame (s u)
  have read (a : Addr) : pr A (r []) (v++a) = pr A (r u) a := by
    exact congrArg (fun z => color A z.2) (congrFun atU a)
  have here : pr A (r u) [] = A.priority (ρ u) := by
    change color A (root (r u)) = _
    rw [aligned_root e]; rfl
  refine ⟨⟨0,path_pos ..,(read _).trans here⟩,?_⟩
  rintro (_|i) lt
  · exact Nat.le_of_eq ((read _).trans here)
  · rw [read,e u,expand,live]
    have eq := quiet_path (A := A) F (fun b => r (u++[b])) d (i+1) lt
    have pos := path_pos F d
    change pr A (changeRoot (.call (ρ u)) (join F (fun b => r (u++[b]))))
      ((path F d).take (i+1)) ≤ _
    cases h : path F d with
    | nil => simp [h] at pos
    | cons b w =>
      rw [h] at eq
      exact Nat.le_trans (Nat.le_of_eq eq) (Nat.zero_le _)

theorem transport (e : Aligned M s ρ r) (live : Ongoing M s δ)
    (vis : ∀ i, Visits γ (loc M s δ i)) :
    MaxEven (fun i => pr A (r []) (pref γ i)) ↔
      MaxEven (fun i => A.priority (ρ (pref δ i))) := by
  apply Stretch.Records.fair (s := cuts M s δ)
  intro i
  exact (peaks e (marked e live i) (live i) (δ i)).segment (vis i) (vis (i+1))

theorem lift_bad (e : Aligned M s ρ r) (bad : Bad A (r []) γ) :
    ∃ δ, Ongoing M s δ ∧ ∀ i, Visits γ (loc M s δ i) := by
  let X := {z : Addr × Addr // sub (r []) z.2 = r z.1 ∧ Visits γ z.2}
  let first : X := ⟨([],[]),rfl,rfl⟩
  have choices (z : X) :
      stop M (s z.val.1) = none ∧
        ∃ d, Visits γ (z.val.2 ++ path (M.frame (s z.val.1)) d) := by
    have h := z.property.1.trans (e z.val.1)
    rw [expand] at h
    cases st : stop M (s z.val.1) with
    | none =>
      rw [st] at h
      exact ⟨rfl,through (F := M.frame (s z.val.1)) (r := fun d => r (z.val.1++[d]))
        bad ⟨z.property.2,fun b w => congrFun h (b::w)⟩⟩
    | some S =>
      rw [st] at h
      exact (avoid (S := S) bad ⟨z.property.2,fun b w => congrFun h (b::w)⟩).elim
  let bit (z : X) := (choices z).2.choose
  let next (z : X) : X := ⟨(z.val.1++[bit z],z.val.2++path (M.frame (s z.val.1)) (bit z)),
    enter e z.property.1 (choices z).1 _,(choices z).2.choose_spec⟩
  let seq : Nat → X := Nat.rec first fun _ z => next z
  let δ : Word.Ray := fun i => bit (seq i)
  have src (i) : pref δ i = (seq i).val.1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pref_succ,ih]
  have tgt (i) : loc M s δ i = (seq i).val.2 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [loc,src,ih]
  exact ⟨δ,fun i => by rw [src]; exact (choices _).1,
    fun i => by rw [tgt]; exact (seq i).property.2⟩

theorem fair_iff (e : Aligned M s ρ r) :
    Fair A (r []) ↔ ∀ δ, Ongoing M s δ → MaxEven (fun i => A.priority (ρ (pref δ i))) := by
  constructor
  · intro fair δ live
    obtain ⟨γ,h⟩ := extend_path M s δ
    exact (transport e live h).mp (fair γ)
  · intro fair γ
    apply Classical.byContradiction
    intro bad
    obtain ⟨δ,live,h⟩ := lift_bad e bad
    exact bad ((transport e live h).mpr (fair δ live))

end Index.Domain.Encoding.Image
