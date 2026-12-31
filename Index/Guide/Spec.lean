import Index.Inclusion

namespace Index.Guide
open Factor
variable {l : Nat}
abbrev Row (Y : Aut l) := Y.Q → Y.Q → Y.Q → Bool

def Bad (Y : Aut l) (t : InputTree l) (f : Addr → Row Y) :=
  ∃ (δ : Word.Ray) (q : Nat → Y.Q), Y.initial (q 0) ∧
    (∀ i, ∃ a b, Y.delta (t (Odd.pref δ i)) (q i) a b ∧
      f (Odd.pref δ i) (q i) a b = δ i ∧
      (if δ i then b else a) = q (i+1)) ∧ MaxEven (fun i => Y.priority (q i))

structure Spoilers (Y : Aut l) : Prop where
  tree : ∀ t, ¬Y.accepts t → ∃ f, ¬Bad Y t f
  product : ∀ B : Aut l, (∀ t, B.accepts t → ¬Y.accepts t) →
    ∃ g : B.Q → Fin l → B.Q → B.Q → Row Y, ∀ t β, B.Accepting t β →
      ¬ Bad Y t (fun u => g (β u) (t u) (β (u++[false])) (β (u++[true])))

end Index.Guide
