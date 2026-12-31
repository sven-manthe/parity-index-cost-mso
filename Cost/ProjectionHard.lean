import Cost.ProjectionReduction
import Cost.MachineComplete

/-! The fixed-machine reduction on binary safety inputs. The finite
interpreter obligations and the compilation of the finite boundedness
test into the arithmetic model are exposed separately. -/
namespace Cost.Projection
open Index Cost.Machine Cost.Machine.Shape

variable (p : List Pilot.Op) (m : Nat)

abbrev TapeAlphabet := TM.Letter p m

local instance tapeEq : DecidableEq (TM.Letter p m) := TM.letterEq p m
local instance tapeInhabited : Inhabited (TM.Letter p m) :=
  ⟨TM.initialLetter p m false false⟩

def singlesScans (x : Nat) : Scans (TapeAlphabet p m) :=
  TM.row p m (Unary.singles x)

def singlesAut (x : Nat) :=
  safetyAut (TM.alphabet p m) (safety (singlesScans p m x))

theorem singles_recognizes (x : Nat) :
    Recognizes (TM.system p m) (singlesScans p m x) (singleton x) := by
  intro T restart
  exact TM.single_domain p m x T restart

variable {p m} {w : Nat} (R : RowSource (TapeAlphabet p m) w)

abbrev concreteSource := R.source (TM.alphabet p m)

def projectedProblem (x : Nat) :=
  ∃ k, ∀ t, (singlesAut p m x).accepts t → (concreteSource R).project t k

def boundedTest (S : STree (alphabet (TM.alphabet p m)).elems.length) (x : Nat) :=
  Limit.trees.adapt.test S (guard (singlesAut p m x)) = true

theorem projected_iff (ok : R.Correct (TM.alphabet p m)) (x : Nat) :
    projectedProblem R x ↔ Sentence (TM.system p m) x := by
  exact (RowSource.projected_bounded (TM.system p m) (singlesScans p m x)
    (singleton x) ok (singles_recognizes p m x)).trans
      ((row_width.singleton_iff (TM.system p m) x).trans
        (singleton_blocks (TM.system p m) x).symm)

theorem representation_iff (ok : R.Correct (TM.alphabet p m))
    {S : STree (alphabet (TM.alphabet p m)).elems.length}
    (rep : Representative (concreteSource R) S) (x : Nat) :
    boundedTest S x ↔ Sentence (TM.system p m) x := by
  exact (representative_test (TM.system p m) (singlesScans p m x) (singleton x) ok
    (singles_recognizes p m x) rep).trans
      ((row_width.singleton_iff (TM.system p m) x).trans
        (singleton_blocks (TM.system p m) x).symm)

/-- Only the rejection half of an effective implementation of the
finite test is needed for the nonrepresentability contradiction. -/
theorem no_representation (ok : R.Correct (TM.alphabet p m))
    (undec : ¬ SigmaOne (fun x => ¬ Sentence (TM.system p m) x))
    {S : STree (alphabet (TM.alphabet p m)).elems.length}
    (effective : SigmaOne (fun x => ¬ boundedTest S x)) :
    ¬ Representative (concreteSource R) S := by
  intro rep
  apply undec
  obtain ⟨Q,decides,equiv⟩ := effective
  exact ⟨Q,decides,fun x => (not_congr (representation_iff R ok rep x).symm).trans (equiv x)⟩

/-- A fixed universal source and a fixed safety-domain family suffice.
The theorem states the exact remaining interpreter and effective-test
hypotheses for the full manuscript claim. -/
theorem fixed_projection :
    ∃ (p : List Pilot.Op) (m : Nat),
      ∀ {w : Nat} (R : RowSource (TapeAlphabet p m) w) (_ok : R.Correct (TM.alphabet p m)),
      Complete SigmaOne (projectedProblem R) ∧
      (∀ t X, ∃ k, (concreteSource R).cap t X k) ∧
      (∀ S : STree (alphabet (TM.alphabet p m)).elems.length,
        DecidableProblem (boundedTest S) → ¬ Representative (concreteSource R) S) := by
  obtain ⟨p,m,_,_,_,hc,_,_,_,_,_,negative,_,_⟩ := Cost.Machine.complete
  refine ⟨p,m,fun R ok => ⟨?_,(concreteSource R).finite ok.fallback,?_⟩⟩
  · have eq : projectedProblem R = Sentence (TM.system p m) :=
      funext fun x => propext (projected_iff R ok x)
    exact eq.symm ▸ hc
  · intro S dec
    exact no_representation R ok negative (Sim.sigma_of_decider dec).2

end Cost.Projection
