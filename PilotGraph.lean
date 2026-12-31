import PilotTypes

namespace Pilot.Finite
open Index

/-- A numbered generator. Unreachable states are allowed. -/
structure Graph (l k : Nat) where
  start : Fin k
  label : Fin k → Fin l
  left : Fin k → Fin k
  right : Fin k → Fin k

def Graph.step {l k} (g : Graph l k) (v : Fin k) (d : Bool) :=
  if d then g.right v else g.left v
def Graph.tree {l k} (g : Graph l k) : List Bool → Fin l :=
  fun a => g.label (a.foldl g.step g.start)
def Graph.code {l k} (g : Graph l k) := pair g.start.val
  (pair (array Fin.val g.label) (pair (array Fin.val g.left) (array Fin.val g.right)))

end Pilot.Finite
