import Index.Pair.Finite

namespace Index.Pair.FiniteGame

/-- Fixed choices on an invariant containing the initial vertex. -/
structure Policy (F : FiniteGame) (v : F.V) where
  live : F.V → Prop
  initial : live v
  choose : ∀ a, live a → F.U
  legal : ∀ a h, F.legal a (choose a h) = true
  closed : ∀ a h d, live (F.next a (choose a h) d)
  fair : ∀ (a : Nat → F.V) (h : ∀ i, live (a i)) (d : Nat → F.D),
    (∀ i, a (i+1) = F.next (a i) (choose (a i) (h i)) (d i)) → F.game.fair a

end Index.Pair.FiniteGame
