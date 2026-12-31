import Cost.Cap
import Cost.Guess

/-! Regular sections. Intersect with the graph of a fixed first
track by remembering the current generator state. -/
namespace Cost
open Index Index.Factor
open Cost.Prefix

variable {l m n : Nat} {X : Type}
  (A : Aut m) (xs : Listing X) (f : Fin l → X → Fin m)
  (root : Fin n) (next : Fin n → Bool → Fin n) (label : Fin n → Fin l)

def restrict : Whole m where
  Q := A.Q × Fin n
  U := A.Q × A.Q
  states := .prod (.fin _) (.fin _)
  moves := .prod (.fin _) (.fin _)
  eq := inferInstance
  eqU := inferInstance
  initial s := A.initial s.1 && decide (s.2 = root)
  legal s y a := A.delta y s.1 a.1 a.2 &&
    xs.elems.any (fun x => decide (f (label s.2) x = y))
  next s _ a d := ((if d then a.2 else a.1),next s.2 d)
  priority s := A.priority s.1

theorem restrict_iff {t : InputTree l} (gen : ∀ u : Addr, label (u.foldl next root) = t u)
    (s : InputTree m) :
    (restrict A xs f root next label).automaton.accepts s ↔ A.accepts s ∧ ∃ x, join f t x = s := by
  rw [Whole.automaton_iff]
  constructor
  · rintro ⟨q,a,start,leg,step,par⟩
    change Addr → A.Q × Fin n at q
    change Addr → A.Q × A.Q at a
    have eq (u : Addr) : (q u).2 = u.foldl next root := by
      induction u using Labeling.snocInd with
      | nil => exact of_decide_eq_true (Bool.and_eq_true_iff.mp start).2
      | snoc u d ih =>
        rw [step,List.foldl_append]
        exact congrArg (fun x => next x d) ih
    have choice (u : Addr) : ∃ x, f (t u) x = s u := by
      obtain ⟨x,_,h⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (leg u)).2
      refine ⟨x,?_⟩
      rw [← gen u,← eq u]
      exact of_decide_eq_true h
    obtain ⟨x,hx⟩ := Classical.axiomOfChoice choice
    refine ⟨⟨fun u => (q u).1,⟨(Bool.and_eq_true_iff.mp start).1,?_⟩,par⟩,x,funext hx⟩
    intro u
    dsimp only; rw [step,step]
    exact (Bool.and_eq_true_iff.mp (leg u)).1
  · rintro ⟨⟨q,⟨init,step⟩,par⟩,x,rfl⟩
    refine ⟨fun u => (q u,u.foldl next root),fun u => (q (u++[false]),q (u++[true])),
      Bool.and_eq_true_iff.mpr ⟨init,decide_eq_true rfl⟩,?_,?_,par⟩
    · intro u
      refine Bool.and_eq_true_iff.mpr ⟨step u,List.any_eq_true.mpr ⟨x u,xs.covers _,?_⟩⟩
      exact decide_eq_true (congrArg (fun y => f y (x u)) (gen u))
    · intro u d
      cases d <;> exact Prod.ext rfl (by simp [List.foldl_append,restrict])

include xs in
theorem regular_section {t : InputTree l} (reg : Generated t n)
    (yes : ∃ x, A.accepts (join f t x)) :
    ∃ x, A.accepts (join f t x) ∧ ∃ j, Generated (join f t x) j := by
  obtain ⟨root,next,label,h⟩ := reg
  obtain ⟨x,hx⟩ := yes
  let P := restrict A xs f root next label
  have eq := restrict_iff A xs f root next label h
  obtain ⟨s,j,acc,gen⟩ := regular_basis P.automaton ⟨_,(eq _).mpr ⟨hx,x,rfl⟩⟩
  obtain ⟨acc,y,rfl⟩ := (eq _).mp acc
  exact ⟨y,acc,j,gen⟩

end Cost
