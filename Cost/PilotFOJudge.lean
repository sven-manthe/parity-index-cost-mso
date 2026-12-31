import Cost.PilotFO
import Cost.PilotJudge

namespace Cost.Computation
open Pilot Pilot.Finite
open scoped Classical
open Cost.Syntax

variable {X : Type 1} {e : X → Store} {n : Nat}

theorem parse_test_build {z b : X → Nat} (hz : Builds e n z) (hb : Builds e n b) :
    Tests e n (fun x => Parse.test (z x) (b x)) := by
  let p x := Embed.hard (Parse.parse (z x))
  have eval := closedTest p (hard_parse_build hz) hb
  apply ((parse_valid hz).both eval).congr
  intro x
  have E := Formula.fixed_iff (p x) (b x)
  have bools : decide ((p x).eval (b x) Formula.blank) = (p x).fixed (b x) :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans E.symm)
  simp only [bools,Parse.test,p]


theorem parse_test_decides :
    Machine.Decides (fun z _ b => Parse.test z b = true) := by
  apply decide3
  intro Y d m z j b hz hj hb
  exact judge (parse_test_build hz hb) (fun _ => Iff.rfl)

theorem parse_holds_sigmaOne : Machine.SigmaOne Machine.Shape.Five.Holds :=
  ⟨_,parse_test_decides,Parse.holds_iff⟩

end Cost.Computation
