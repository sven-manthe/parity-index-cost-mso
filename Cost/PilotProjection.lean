import Cost.PilotThreshold
import Cost.ProjectionConclusion

/-! Uniform arithmetic upper bound, using semantic complementation
and inclusion on the projected tables. No uniformity hypothesis on
the observer construction is needed. -/
namespace Cost.Projection.DomainCode
open Index Pilot Pilot.Tree.Joint Effective Cost.Machine

theorem decoded {z : Root → Nat} (number : Builds env 1 z) (l : Nat) :
    Builds env 1 (fun x => table (Index.Table.write (decode l (z x)).aut)) := by
  apply Computation.write _ (decode_dim number)
  · intro Y d m p h i hi
    apply ((h (decode_initial (l := l) number)).atIndex hi).congr
    intro y
    exact vec_get ..
  · intro; intros; exact constant 0
  · intro Y d m p h a q i j ha hq hi hj
    exact checked number p h a q i j ha hq hi hj

theorem projected {l w : Nat} (F : Source l w) {k : Root → Nat} (h : Builds env 1 k) :
    ∃ B : Root → Index.Table l, Builds env 1 (fun x => table (B x)) ∧
      ∀ x t, (B x).accepts t ↔ F.project t (k x) := by
  obtain ⟨B,hB,eq⟩ := Computation.complement (Threshold.uniform F.machine.tabulate h)
  refine ⟨_,Computation.project (l := l) hB,?_⟩
  intro x t
  rw [← Index.Table.accepts_iff,Index.Table.read_write,forgetBit_iff]
  apply exists_congr
  intro X
  rw [Index.Table.accepts_iff,eq,← Index.Table.accepts_iff,Index.Table.read_write]
  exact not_congr (Threshold.compile_iff ..)

theorem decide_uniform {l w : Nat} (F : Source l w) :
    Decides (fun z _ k => ∀ t, (decode l z).aut.accepts t → F.project t k) := by
  classical
  obtain ⟨B,hB,eq⟩ := projected F input.tail
  have test := Pilot.Finite.inclusion (decoded input.head l) hB
  have first : Builds Sim.testEnv 3 (fun x => x.1) :=
    (proj (i := 0) (by decide)).congr (by intro; rfl)
  have third : Builds Sim.testEnv 3 (fun x => x.2.2) :=
    (proj (i := 2) (by decide)).congr (by intro; rfl)
  apply Builds.machine
  apply (unary_comp (first.pair third) test).congr
  intro x
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,eq,← Index.Table.accepts_iff,Index.Table.read_write,
    head,tail,select_pair]

theorem sigma (p : List Pilot.Op) (m : Nat) : SigmaOne (problem p m) :=
  ⟨_,decide_uniform (exampleSource p m),fun _ => Iff.rfl⟩

end Cost.Projection.DomainCode

namespace Cost.Projection
open Cost.Machine

theorem projection_complete :
    ∃ (p : List Pilot.Op) (m : Nat),
      Complete SigmaOne (DomainCode.problem p m) ∧ ProjectionProperties (exampleSource p m) := by
  obtain ⟨p,m,props,hard,_⟩ := projection_and_strictness_coded
  exact ⟨p,m,⟨DomainCode.sigma p m,hard⟩,props⟩

end Cost.Projection
