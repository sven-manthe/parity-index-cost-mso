import Index.Pair.Game
import Index.Sharp.Control

/-! A finite double parity game. Test every positional reply, using
closed sets for reachability in the remaining one-player graph. -/
namespace Index.Pair

structure FiniteGame where
  V : Type
  U : Type
  D : Type
  defaultD : D
  vertices : Listing V
  moves : Listing U
  dirs : Listing D
  eq : DecidableEq V
  eqU : DecidableEq U
  legal : V → U → Bool
  next : V → U → D → V
  pr : Bool → V → Nat

namespace FiniteGame
variable (F : FiniteGame)

def game : Game where
  V := F.V
  U := F.U
  D := F.D
  defaultD := F.defaultD
  legal := fun v u => F.legal v u
  next := F.next
  pr := F.pr

instance : DecidableEq F.V := F.eq
instance : DecidableEq F.U := F.eqU

abbrev Reply := F.V → F.U → F.D
abbrev Graph := F.V → F.V → Bool

def replies : Listing F.Reply := F.vertices.func (F.moves.func F.dirs)

def edge (r : F.Reply) : F.Graph :=
  fun x y => F.moves.elems.any fun u => F.legal x u && decide (F.next x u (r x u) = y)

def reach (E : F.Graph) (x y : F.V) : Bool :=
  (F.vertices.func Listing.bool).elems.all fun S =>
    ! S x || S y || F.vertices.elems.any fun i =>
      S i && F.vertices.elems.any fun j => E i j && ! S j

def pos (E : F.Graph) (x y : F.V) : Bool :=
  F.vertices.elems.any fun z => E x z && F.reach E z y

def peak (x y : F.V) (i : Bool) : F.V := if i then y else x

def loopEdge (r : F.Reply) (x y : F.V) : F.Graph :=
  fun a b => F.edge r a b && Listing.bool.elems.all fun i =>
    decide (F.pr i a ≤ F.pr i (F.peak x y i))

def lasso (r : F.Reply) (v x y : F.V) : Bool :=
  (Listing.bool.elems.all fun i => decide (F.pr i (F.peak x y i) % 2 = 0)) &&
    F.reach (F.edge r) v x &&
    F.pos (F.loopEdge r x y) x y &&
    F.pos (F.loopEdge r x y) y x

def test (v : F.V) : Bool :=
  F.replies.elems.all fun r =>
    F.vertices.elems.any fun x => F.vertices.elems.any fun y => F.lasso r v x y

end FiniteGame
end Index.Pair
