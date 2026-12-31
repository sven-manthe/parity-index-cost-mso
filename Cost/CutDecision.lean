import Cost.CutCode
import Cost.SizeLast

namespace Cost.Size
open Index Index.Factor
open Cost.Syntax
open Pilot Pilot.Finite

/-- On the EAEA order, a computable bound on syntax size supplies
a single sufficient cap for the fixed-threshold decision. -/
theorem positive {X : Type 1} {e : X → Store} {n : Nat}
    (p : X → Formula.Closed) (order : ∀ i, Blocks.InOrder [true,false,true,false] (p i))
    (bound : Major e n (fun i => weightF (p i))) :
    ∃ k, Builds e n k ∧ ∀ i, Embed.Finite (p i) ↔ (p i).eval (k i) Formula.blank := by
  apply positive_using _ p order bound
  intro x y z u mat hl hu hm
  letI : ∀ i, DecidableEq (Four.Block (u i)) := fun i => Listing.decFunc (.fin (u i))
  exact lastMajor (fun i => Four.letters (u i)) (fun _ _ => false)
    (fun i => Four.lookup (x i) (y i) (z i) (u i)) mat hl hu hm

end Cost.Size
