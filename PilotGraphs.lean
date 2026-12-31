import PilotGraph
import PilotActive

/-! Enumerate every numbered binary generator, allowing unreachable vertices. -/
namespace Pilot.Finite
open Index
open Pilot.Tree (fins)

private def fields (l k : Nat) :=
  let step := Listing.arr k (.fin k)
  (Listing.fin k).prod ((Listing.arr k (.fin l)).prod (step.prod step))

def graphs (l k : Nat) : Listing (Graph l k) where
  elems := (fields l k).elems.map (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩)
  covers g := List.mem_map.mpr ⟨(g.start,g.label,g.left,g.right),(fields l k).covers _,rfl⟩

variable {X : Type 1} {e : X → Store} {n} {l k : X → Nat}

private theorem finArrays (a : Builds e n l) (b : Builds e n k) :
    Games.Presents e n (fun x => Listing.arr (k x) (.fin (l x))) (fun _ => array Fin.val) := by
  refine ⟨?_,arrays (fun x => List.finRange (l x)) (fun _ => Fin.val) (fins a).lst b⟩
  intro x u v h
  funext i
  have t := congrArg (fun z => priority z i.val) h
  simp only [array_read] at t
  exact Fin.ext t

theorem graph_codes (a : Builds e n l) (b : Builds e n k) :
    Listed e n (fun x => (graphs (l x) (k x)).elems.map Graph.code) := by
  have step := finArrays b b
  simp only [graphs,List.map_map]
  exact ((fins b).prod ((finArrays a b).prod (step.prod step))).lst

end Pilot.Finite

#print axioms Pilot.Finite.graph_codes

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for ax in ← collectAxioms ``Pilot.Finite.graph_codes do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
