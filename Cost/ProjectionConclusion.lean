import Cost.ProjectionFixedCap
import Cost.Strict

/-! The projection and strictness statements for the same fixed
one-set S-Büchi machine. -/
namespace Cost.Projection
open Index Index.Limit Cost.Machine

structure ProjectionProperties {l w : Nat} (F : Source l w) : Prop where
  boundSearch : ∀ D : Aut l, (∃ n, F.boundSearch D n = true) ↔
    ∃ k, ∀ t, D.accepts t → F.project t k
  fixedCap : ∀ k, DecidableProblem (fun z => F.boundTest (DomainCode.decode l z).aut k = true)
  finite : ∀ t X, ∃ k, F.cap t X k
  buchi : ∀ q x move d, let r := F.machine.priority q x move d; r = 1 ∨ r = 2
  nonrepresentation : ∀ S : STree l, ¬ Representative F S
  strictness : ∀ B : JointB l, ¬ JointRepresentative F B

theorem ProjectionProperties.of_nonrepresentation {l w : Nat} (F : Source l w)
    (finite : ∀ t X, ∃ k, F.cap t X k)
    (obstruction : ∀ S : STree l, ¬ Representative F S) : ProjectionProperties F :=
  ⟨F.boundSearch_iff,DomainCode.fixed_cap_decides F,finite,F.machine_buchi,obstruction,
    strict F obstruction⟩

theorem projection_and_strictness :
    ∃ (p : List Pilot.Op) (m : Nat),
      Complete SigmaOne (projectedProblem (rowExample p m)) ∧
      ProjectionProperties (exampleSource p m) := by
  obtain ⟨p,m,hard,finite,obstruction⟩ := one_set_example_exact
  exact ⟨p,m,hard,ProjectionProperties.of_nonrepresentation _ finite obstruction⟩

/-- Every arithmetic Σ₁ problem reduces by a Pilot program to boundedness
on an arbitrary numerically coded deterministic safety domain. The same
problem has a total executable cutoff test `DomainCode.search`. -/
theorem projection_and_strictness_coded :
    ∃ (p : List Pilot.Op) (m : Nat),
      ProjectionProperties (exampleSource p m) ∧
      (∀ R, SigmaOne R → ∃ f, Computable f ∧ ∀ x, DomainCode.problem p m (f x) ↔ R x) ∧
      (∀ z, DomainCode.problem p m z ↔ ∃ n, DomainCode.search p m z n = true) := by
  obtain ⟨c,body⟩ := Sim.body_exists
  let m := Pilot.width c + 2
  let p := Sim.machine c
  have found (x j : Nat) : Halts (TM.system p m) x j ↔ ∃ t, Sim.found x j t = true := by
    rw [TM.halts_iff]
    exact Sim.loop_iff (m := m+2) (by unfold m; omega) (by unfold m; omega) body x j
  have sem := (identify _ found).1
  have negative : ¬ SigmaOne (fun x => ¬ Sentence (TM.system p m) x) :=
    sem.symm ▸ Sim.complement_not_sigma
  have obstruction : ∀ S, ¬ Representative (exampleSource p m) S := by
    intro S
    exact no_representation (rowExample p m) (example_correct p m) negative
      (Sim.sigma_of_decider (Effective.effective_test p m S)).2
  refine ⟨p,m,ProjectionProperties.of_nonrepresentation _ (example_finite p m) obstruction,?_,?_⟩
  · intro R arith
    exact DomainCode.reduces p m sem arith
  · exact DomainCode.computed_search p m

end Cost.Projection
