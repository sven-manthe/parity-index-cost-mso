import Cost.AlternatingEmbed

/-! Initial transitions may be pooled without an extra input step.
The base state field in T is immaterial here. The selected initial
set may be empty. -/
namespace Cost.AlternatingS
open Index Index.Factor
variable {l : Nat} (T : STree l) (initial : T.Q → Bool)

def pooled : STree l where
  Q := Option T.Q
  M := T.Q × T.M
  C := T.C
  states := T.states.option
  moves := T.states.prod T.moves
  counters := T.counters
  stateEq := by letI := T.stateEq; infer_instance
  start := none
  legal q x m d := (q.isSome || initial m.1) && T.legal (q.getD m.1) x m.2 d
  next q x m d := some (T.next (q.getD m.1) x m.2 d)
  priority q x m d := T.priority (q.getD m.1) x m.2 d
  action q x m d := T.action (q.getD m.1) x m.2 d

def fromState (q : T.Q) : STree l := { T with start := q }

variable (t : InputTree l) (ρ : Addr → T.Q × T.M) (δ : Word.Ray)

theorem pooled_state (i : Nat) :
    (pooled T initial).rayState t ρ δ i =
      if i = 0 then none else
        some ((fromState T (ρ []).1).rayState t (fun u => (ρ u).2) δ i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    erw [STree.rayState,ih,STree.rayState]
    cases i <;> rfl

theorem pooled_ray (k : Nat) :
    (pooled T initial).rayHigh t ρ δ k ↔
      initial (ρ []).1 = true ∧
        (fromState T (ρ []).1).rayHigh t (fun u => (ρ u).2) δ k := by
  have eq (i : Nat) :
      ((pooled T initial).rayState t ρ δ i : Option T.Q).getD (ρ (Odd.pref δ i)).1 =
        (fromState T (ρ []).1).rayState t (fun u => (ρ u).2) δ i := by
    rw [pooled_state]
    cases i <;> rfl
  unfold STree.rayHigh
  dsimp only [pooled] at eq ⊢
  simp only [eq,Bool.and_eq_true]
  constructor
  · rintro ⟨ok,par,check⟩
    exact ⟨(ok 0).1,fun i => (ok i).2,par,check⟩
  · rintro ⟨first,ok,par,check⟩
    refine ⟨fun i => ⟨?_,ok i⟩,par,check⟩
    cases i with
    | zero => exact first
    | succ i => rfl

theorem pooled_iff (k : Nat) :
    (embed (pooled T initial)).high t k ↔
      ∃ q, initial q = true ∧ (fromState T q).high t k := by
  rw [embed_iff]
  constructor
  · rintro ⟨ρ,ok⟩
    exact ⟨_,((pooled_ray T initial t ρ _ k).mp (ok (fun _ => false))).1,
      fun u => (ρ u).2,fun δ => ((pooled_ray T initial t ρ δ k).mp (ok δ)).2⟩
  · rintro ⟨q,h,ρ,ok⟩
    exact ⟨fun u => (q,ρ u),fun δ =>
      (pooled_ray T initial t (fun u => (q,ρ u)) δ k).mpr ⟨h,ok δ⟩⟩

end Cost.AlternatingS
