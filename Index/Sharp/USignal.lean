import Index.Sharp.Unit

namespace Index.Sharp.Block

/-- At a return compare the lower-layer product P followed by the
pending prefix with this return's product. -/
def Signal {X : Type} {A : Alg X} {r : Nat} (D : Block A r) (P : A.M) : Prop :=
  ∃ p x, Returns (A := A) D.prod D.n p x ∧ A.signal (A.mul P p) x = true

end Index.Sharp.Block
