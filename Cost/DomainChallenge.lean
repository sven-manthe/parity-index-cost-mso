import Cost.DomainSingleton

namespace Index.Domain.Challenge
open Factor
open Factor.Odd (pref)

abbrev Paint := Addr → Nat

def Peak (p : Nat → Nat) (i j k : Nat) :=
  (∃ h, i ≤ h ∧ h < j ∧ p h = k) ∧ ∀ h, i ≤ h → h < j → p h ≤ k

def Good (top : Nat) (mixed : Bool) (p : Paint) :=
  (∀ a, p a ≤ top) ∧ (∀ a d, p a = 0 → p (a++[d]) = 0) ∧
  ∀ δ : Word.Ray, MaxEven (fun i => p (pref δ i)) ∧
    (mixed = true → (∀ i, p (pref δ i) ≠ 0) → ∃ n, ∀ i ≥ n, δ i = false)

structure Answer (lo w m : Nat) (p : Paint) where
  state : Addr → Fin m
  score : Addr → Bool → Nat
  range : ∀ a d, lo ≤ score a d ∧ score a d ≤ lo+w
  fair : ∀ δ : Word.Ray, MaxEven (fun i => score (pref δ i) (δ i))
  noLoop : ∀ (δ : Word.Ray) i j k e, i < j →
    state (pref δ i) = state (pref δ j) → k % 2 = 1 → e % 2 = 0 →
    Peak (fun h => p (pref δ h)) i j k →
    Peak (fun h => score (pref δ h) (δ h)) i j e → False

end Index.Domain.Challenge
