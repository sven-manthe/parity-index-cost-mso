import Cost.CutConvert

/-! Scale the cutoff and its translation back to the original B cap
using only the block sizes and the input machine dimensions. -/
namespace Cost.Prefix
open Index Index.Factor
open Pilot.Finite

variable {X : Type 1} {e : X → Pilot.Store} {n : Nat}
  {l m j : X → Nat} {Y Z : X → Type}
  (ys : ∀ x, Listing (Y x)) (zs : ∀ x, Listing (Z x))
  (left : ∀ x, Fin (l x) → Y x → Fin (m x))
  (right : ∀ x, Fin (m x) → Z x → Fin (j x))
  (B : ∀ x, Cost.BTree (j x))
  (q : Major e n (fun x => (B x).states)) (u : Major e n (fun x => (B x).actions))
  (d : Major e n (fun x => (B x).digits)) (p : Major e n (fun x => (B x).pairs))
  (z : Major e n (fun x => (zs x).elems.length))

include u z

private theorem infimum_actions :
    Major e n (fun x => ((B x).infimum (zs x) (right x)).actions) := by
  change Major e n (fun x => ((zs x).prod (Listing.fin (B x).actions)).elems.length)
  simp only [Listing.prod_len,Listing.fin_len]
  exact z.mul u

include q d p

theorem outer_major (hl : Major e n l) (y : Major e n (fun x => (ys x).elems.length)) :
    Major e n (fun x => finiteCap (outer (ys x) (zs x) (left x) (right x) (B x))) := by
  let I (x : X) := (B x).infimum (zs x) (right x)
  have im := infimum_actions zs right B u z
  have v := Convert.converted_states I q im d p
  have a := Convert.converted_moves I q im d p
  have c := Convert.converted_counters I q im d p
  refine finiteCap_major (fun x => outer (ys x) (zs x) (left x) (right x) (B x)) hl v ?_ c
  change Major e n (fun x => ((ys x).prod (I x).convert.moves).elems.length)
  simp only [Listing.prod_len]
  exact y.mul a

theorem outer_down_major {k : X → Nat} (hk : Major e n k) :
    Major e n (fun x => ((B x).infimum (zs x) (right x)).down (k x)) :=
  Convert.down_major (fun x => (B x).infimum (zs x) (right x)) q (infimum_actions zs right B u z) d p hk

end Cost.Prefix
