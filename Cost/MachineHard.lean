import Cost.MachineUniversal
import Cost.MachineTables
import Cost.Reduction

/-! Section 11. The source, the width bounds and the four-block argument
use the same finite row game. These are reductions on semantic predicates.
The scanner arrays below are for entire finite rows. No translation of
these predicates to finite MSO formula codes is used here. -/
namespace Cost.Machine
open Row

variable {α C : Type} {M : System α C}

/-- The two comparison reductions and the sentence reduction share a
single map of parameters. Computable means total in the Pilot model. -/
theorem Universal.reduction (univ : Universal M) (Q : Predicate) (dec : Decides Q) :
    ∃ f, Computable f ∧ ∀ y,
      ((∃ b, Blocks M (singleton (f y)) b) ↔ ∃ s, Q y 0 s) ∧
      (Dominated M (fiber (f y)) (Fixed H) (J M H) ↔ ∀ j, ∃ s, Q y j s) ∧
      (Equivalent M (fiber (f y)) (Fixed H) (J M H) ↔ ∀ j, ∃ s, Q y j s) := by
  obtain ⟨f,comp,h⟩ := univ Q dec
  refine ⟨f,comp,fun y => ?_⟩
  have cmp := compare M (f y)
  have every := forall_congr' (h y)
  exact ⟨(singleton_blocks ..).trans (h y 0),cmp.1.trans every,cmp.2.trans every⟩

/-- Fixed machine and alphabet, fixed everywhere finite costs, varying
external row domains. The first and second domain tests are finite
tables for the singleton and unrestricted-second-input reductions.
The quantifiers over Q and f are inside those over the machine. -/
theorem hardness :
    ∃ (p : List Pilot.Op) (m : Nat),
      let M := TM.system p m
      (∀ x j, Runs M x j 1) ∧
      (∀ T restart, Fixed H T restart (T.len []) ∧ J M H T restart (T.len [])) ∧
      (∀ x T restart,
        (TM.TableDomain p m (Unary.singles x) T restart ↔ Domain M T restart (singleton x)) ∧
        (TM.TableDomain p m (Unary.fibers x) T restart ↔ Domain M T restart (fiber x))) ∧
      ∀ Q, Decides Q → ∃ f, Computable f ∧ ∀ y,
        ((∃ b, Blocks M (singleton (f y)) b) ↔ ∃ s, Q y 0 s) ∧
        (Dominated M (fiber (f y)) (Fixed H) (J M H) ↔ ∀ j, ∃ s, Q y j s) ∧
        (Equivalent M (fiber (f y)) (Fixed H) (J M H) ↔ ∀ j, ∃ s, Q y j s) := by
  obtain ⟨p,m,pos,univ⟩ := source
  exact ⟨p,m,pos,fixed_finite _,fun x T restart =>
    ⟨TM.table_domain p m (Unary.singles_iff x) T restart,
      TM.table_domain p m (Unary.fibers_iff x) T restart⟩,univ.reduction⟩

end Cost.Machine
