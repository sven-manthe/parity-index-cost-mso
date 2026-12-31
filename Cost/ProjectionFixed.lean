import Cost.ProjectionConcrete
import Cost.ProjectionGuard

/-! The concrete everywhere-finite example in the one-set projection
theorem. The regular-input comparison reduces representability to the
finite boundedness test for the fixed source machine's safety family. -/
namespace Cost.Projection
open Index Cost.Machine Cost.Machine.Shape

def guardKit (α : Type) [Inhabited α] : GuardKit α where
  Advice := Guard.Advice
  advice := Guard.advice
  eq := inferInstance
  default := default
  arena := Guard.arena α
  bad _ := Guard.win
  good _ := Guard.lose

variable (p : List Pilot.Op) (m : Nat)

attribute [local instance] tapeEq tapeInhabited

def rowExample :=
  Concrete.source (TM.alphabet p m) (guardKit (TM.Letter p m))

def exampleSource := concreteSource (rowExample p m)

def exampleMachine := (exampleSource p m).machine

theorem example_correct : (rowExample p m).Correct (TM.alphabet p m) :=
  Concrete.correct (TM.alphabet p m) (guardKit (TM.Letter p m))

theorem example_finite (t : InputTree (alphabet (TM.alphabet p m)).elems.length)
    (X : List Bool → Bool) : ∃ k, (exampleSource p m).cap t X k :=
  Concrete.finite_every_pair _ _ t X

theorem example_buchi :
    let S := exampleMachine p m
    ∀ q x move d, let r := S.priority q x move d; r = 1 ∨ r = 2 :=
  (exampleSource p m).machine_buchi

theorem example_private (t : InputTree (alphabet (TM.alphabet p m)).elems.length) (b : Nat) :
    (exampleSource p m).projectGame t b ↔ FixedCost (rawInput (TM.alphabet p m) t) b :=
  Concrete.private_cost (TM.alphabet p m) (guardKit (TM.Letter p m)) t b

theorem example_boundedness (x : Nat) :
    projectedProblem (rowExample p m) x ↔ Sentence (TM.system p m) x :=
  projected_iff _ (example_correct p m) x

theorem example_regular_representative {S : STree (alphabet (TM.alphabet p m)).elems.length}
    (rep : Representative (exampleSource p m) S) (x : Nat) :
    boundedTest S x ↔ Sentence (TM.system p m) x :=
  representation_iff _ (example_correct p m) rep x

/-- Completeness on the fixed parameter-indexed family of deterministic
safety domains, pointwise finiteness, and the regular-input obstruction.
The last clause takes compilation of the finite test into the Pilot
decision model as a hypothesis. -/
theorem one_set_example :
    ∃ (p : List Pilot.Op) (m : Nat),
      Complete SigmaOne (projectedProblem (rowExample p m)) ∧
      (∀ t X, ∃ k, (exampleSource p m).cap t X k) ∧
      (∀ S : STree (alphabet (TM.alphabet p m)).elems.length,
        DecidableProblem (boundedTest S) → ¬ Representative (exampleSource p m) S) := by
  obtain ⟨p,m,h⟩ := fixed_projection
  exact ⟨p,m,h _ (example_correct p m)⟩

end Cost.Projection
