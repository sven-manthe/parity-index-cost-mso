import PilotActive
import PilotJoint
import PilotMonitor

/-! A single machine for domination of finite S and B tree tables.
Only the two automata are supplied as input. -/
namespace Pilot.Tree
open Index Index.Limit Pilot.Games
variable {X : Type 1} {e : X → Store} {n : Nat}
    {F : X → Task} {a : ∀ x, (F x).V → Nat} {b : ∀ x, (F x).U → Nat}

theorem Input.test (t : Input e n F a b) :
    Tests e n (fun x => (F x).test solver) := by
  apply someTests (fun x => (F x).vertices.elems) a _ t.vs.lst
  intro Y d m p h v i
  apply Tests.both (t.initial p h v i)
  have g := t.lift h
  exact muller (fun y => (F (p y)).arena) g.states g.us g.replies
    (fun _ l => (g.lift l).can)
    (fun _ l => (g.lift l).move)
    (fun _ l => (g.lift l).objective)
    (fun y => (F (p y)).beginAt (v y)) (g.beginAt v i)

namespace Joint

theorem solve (g : X → Instance) (h : Builds e n (fun x => code (g x))) :
    Tests e n (fun x => trees.test (g x).T (g x).B) :=
  Tests.neg (prepare g h).test

theorem machine : Computes single 1 (fun i => (trees.test i.T i.B).toNat) :=
  (Tests.neg ready.test).machine

theorem decision :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ i : Instance, ∃ t : Store,
      Reaches program (0,encode m (Pilot.input single 1 i)) (program.length,encode m t) ∧
      step program (program.length,encode m t) = none ∧ t 1 ≤ 1 ∧
      (t 1 = 1 ↔ Dominated i.T.machine i.B) := by
  obtain ⟨m,h,p,out⟩ := machine
  refine ⟨m,h,p,fun i => ?_⟩
  obtain ⟨t,_,e,path,halt⟩ := out i
  refine ⟨t,path,halt,?_,?_⟩
  · rw [e]; dsimp only; cases trees.test i.T i.B <;> decide
  rw [e,← trees.correct]
  dsimp only
  cases trees.test i.T i.B <;> simp
end Joint
end Pilot.Tree

#print axioms Pilot.Tree.Joint.solve
#print axioms Pilot.Tree.Joint.machine
#print axioms Pilot.Tree.Joint.decision

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Tree.Joint.solve, ``Pilot.Tree.Joint.machine, ``Pilot.Tree.Joint.decision] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
