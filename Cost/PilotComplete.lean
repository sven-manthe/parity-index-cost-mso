import Cost.PilotFOJudge
import Cost.PilotDecision
import Cost.Hierarchy

/-! The reductions now end in the same prefix codes read by the
uniform fixed-budget and block-order machines. -/
namespace Cost.Computation
open Pilot Pilot.Finite Syntax Machine Machine.Shape.Five

theorem holds_complete : Complete SigmaOne Holds := by
  refine ⟨parse_holds_sigmaOne,fun R g => ?_⟩
  obtain ⟨f,h,_,t⟩ := Shape.Five.hard R g
  exact ⟨f,h,t⟩

abbrev Unary (f : Nat → Nat) := Builds (fun x _ => x) 1 f

theorem translate_unary {f g : Nat → Nat} (h : Unary f)
    (test : ∀ {X : Type 1} {e : X → Store} {n} {a : X → Nat},
      Builds e n a → Builds e n (fun x => g (a x))) : Unary (fun x => g (f x)) := by
  have b := h.pull (d := fun x : ULift.{1} Nat => fun _ => x.down)
    ULift.down (Nat.le_refl _) (by intro _ _ _; rfl)
  exact (test b).pull ULift.up (Nat.le_refl _) (by intro _ _ _; rfl)

theorem sentence_complete (P : Problem) (upper : SigmaOne P)
    (agree : ∀ F, P (code (Embed.hard F)) ↔ Embed.Finite (Embed.hard F)) :
    Complete SigmaOne P := by
  obtain ⟨Φ,C,B,_,eq⟩ := generator
  refine ⟨upper,?_⟩
  rintro R ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := Sim.tag dec
  have id : Unary (fun x => x) := proj (i := 0) (by decide)
  have ex := expand_build Φ C B ((constant a).pair id)
  have b := translate_unary (g := fun z => code (Embed.hard (Parse.parse z))) ex
    (fun h => hard_parse_build h)
  simp only [Parse.roundtrip] at b
  refine ⟨_,b.machine,fun y => ?_⟩
  rw [agree]
  change Embed.Finite (Embed.family Φ C B (pair a y)) ↔ _
  exact (iff_of_eq (congrFun ((Embed.same_family Φ C B).trans eq) _)).trans
    ((test y 0).trans (h y).symm)

theorem finite_complete : Complete SigmaOne finite :=
  sentence_complete _ finite_sigma (fun _ => finite_code _)

theorem fragment_complete {l : List Bool} (sub : [false,true,false,true].Sublist l) :
    Complete SigmaOne (fragment l) :=
  sentence_complete _ (fragment_sigma l)
    (fun F => fragment_code l (Blocks.include_order sub _ (Blocks.hard_member F)))

theorem longer_complete (e : Bool) (k : Nat) :
    Complete SigmaOne (fragment (Blocks.alternating e (k+5))) :=
  fragment_complete (Blocks.longer e k)

end Cost.Computation
