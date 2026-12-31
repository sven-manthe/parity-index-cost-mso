import Index.Limit.Muller
import Index.Limit.Joint
import Index.Limit.FromEve
import Index.Limit.FromAdam

/-! No external games or cost automata oracle is required. A single
winning initial vertex suffices. If all answers are negative, take
a common threshold over the finite set of initial vertices. -/
namespace Index.Limit

namespace Task
variable (F : Task)

def test (D : Solver) :=
  F.vertices.elems.any (fun x => F.initial x && D.test F.arena (F.beginAt x))

theorem test_iff (D : Solver) : F.test D = true ↔ F.unbounded := by
  rw [test,List.any_eq_true]
  constructor
  · rintro ⟨x,_,e⟩
    obtain ⟨init,yes⟩ := Bool.and_eq_true_iff.mp e
    obtain ⟨H⟩ := D.yes _ _ yes
    exact ⟨H.states.elems.length,fun k => ⟨x,init,of_eve H k⟩⟩
  rintro ⟨b,h⟩
  apply Classical.byContradiction
  intro no
  have bound (xs : List F.V) :
      ∃ K, ∀ k ≥ K, ∀ x ∈ xs, F.initial x → ¬F.Witness x b k := by
    induction xs with
    | nil => exact ⟨0,fun _ _ _ a => (List.not_mem_nil a).elim⟩
    | cons x xs ih =>
      obtain ⟨K,old⟩ := ih
      have head : ∃ J, ∀ k ≥ J, F.initial x → ¬F.Witness x b k := by
        by_cases start : F.initial x = true
        · have neg : D.test F.arena (F.beginAt x) = false := by
            cases e : D.test F.arena (F.beginAt x) with
            | false => rfl
            | true => exact (no ⟨x,F.vertices.covers _,Bool.and_eq_true_iff.mpr ⟨start,e⟩⟩).elim
          obtain ⟨H⟩ := D.no _ _ neg
          exact ⟨Defense.cap H b,fun k ge _ => of_adam H b k ge⟩
        exact ⟨0,fun _ _ e => (start e).elim⟩
      obtain ⟨J,fresh⟩ := head
      refine ⟨max J K,?_⟩
      intro k ge y mem
      rcases List.mem_cons.mp mem with rfl|a
      · exact fresh k (by omega)
      exact old k (by omega) y a
  obtain ⟨K,cap⟩ := bound F.vertices.elems
  obtain ⟨x,start,w⟩ := h K
  exact cap K (Nat.le_refl _) x (F.vertices.covers _) start w

end Task

def trees : TreeAlgorithm where
  test T B := !(joint T B).test solver
  correct T B := by
    simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,Task.test_iff,joint_iff,Classical.not_not]

end Index.Limit
