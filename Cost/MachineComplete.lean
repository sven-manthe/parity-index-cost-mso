import Cost.MachineHard
import Cost.MachineHierarchy

/-! Completeness and undecidability for the parameter-indexed semantic
problems. The input of a decision problem is the single number x.
The finite row tests are obtained from x by TM.tables. This does
not decide or classify the set of arbitrary MSO syntax codes. -/
namespace Cost.Machine
open Row

variable {α C : Type} (M : System α C)

def Sentence (x : Nat) := ∃ b, Blocks M (singleton x) b
def Domination (x : Nat) := Dominated M (fiber x) (Fixed H) (J M H)
def Equivalence (x : Nat) := Equivalent M (fiber x) (Fixed H) (J M H)

theorem identify (found : ∀ x j, Halts M x j ↔ ∃ t, Sim.found x j t = true) :
    Sentence M = Sim.single ∧ Domination M = Sim.all ∧ Equivalence M = Sim.all := by
  refine ⟨?_,?_,?_⟩
  · exact funext fun x => propext ((singleton_blocks M x).trans (found x 0))
  · exact funext fun x => propext ((compare M x).1.trans (forall_congr' (found x)))
  · exact funext fun x => propext ((compare M x).2.trans (forall_congr' (found x)))

/-- The diagonal arguments exclude even existential recognition of
the complement of the sentence problem and of either comparison problem. -/
theorem complete :
    ∃ (p : List Pilot.Op) (m : Nat),
      let M := TM.system p m
      (∀ x j, Runs M x j 1) ∧
      (∀ T restart, Fixed H T restart (T.len []) ∧ J M H T restart (T.len [])) ∧
      (∀ x T restart,
        (TM.TableDomain p m (Unary.singles x) T restart ↔ Domain M T restart (singleton x)) ∧
        (TM.TableDomain p m (Unary.fibers x) T restart ↔ Domain M T restart (fiber x))) ∧
      Complete SigmaOne (Sentence M) ∧
      Complete PiTwo (Domination M) ∧ Complete PiTwo (Equivalence M) ∧
      ¬ DecidableProblem (Sentence M) ∧
      ¬ DecidableProblem (Domination M) ∧ ¬ DecidableProblem (Equivalence M) ∧
      ¬ SigmaOne (fun x => ¬ Sentence M x) ∧
      ¬ SigmaOne (Domination M) ∧ ¬ SigmaOne (Equivalence M) := by
  obtain ⟨c,body⟩ := Sim.body_exists
  let m := Pilot.width c + 2
  let p := Sim.machine c
  have found (x j : Nat) : Halts (TM.system p m) x j ↔ ∃ t, Sim.found x j t = true := by
    rw [TM.halts_iff]
    exact Sim.loop_iff (m := m+2) (by unfold m; omega) (by unfold m; omega) body x j
  refine ⟨p,m,?_,fixed_finite _,fun x T restart =>
    ⟨TM.table_domain p m (Unary.singles_iff x) T restart,
      TM.table_domain p m (Unary.fibers_iff x) T restart⟩,?_⟩
  · intro x j s hs
    have z : s = 0 := by omega
    subst s
    rfl
  · obtain ⟨one,dom,equiv⟩ := identify _ found
    rw [one,dom,equiv]
    exact ⟨Sim.single_complete,Sim.all_complete,Sim.all_complete,Sim.single_undecidable,
      Sim.all_undecidable,Sim.all_undecidable,Sim.complement_not_sigma,
      Sim.all_not_sigma,Sim.all_not_sigma⟩

end Cost.Machine
