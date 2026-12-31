import Index.Sharp.Rank
import Index.Sharp.UColor

/-! A finite sequence of tokens. Indices are local cuts; the cut map
names the corresponding absolute letter positions. -/
namespace Index.Sharp
variable {X : Type}

/-- Completion of a return at local cut j. Cut zero is never colored. -/
def Returns {A : Alg X} (prod : Nat → Nat → A.M) (j : Nat) (p x : A.M) : Prop :=
  ∃ i, 0 < i ∧ i < j ∧ prod 0 i = p ∧ prod 0 j = p ∧ prod i j = x ∧
    ∀ l, i < l → l < j → prod 0 l ≠ p

structure Block (A : Alg X) (r : Nat) where
  n : Nat
  cut : Nat → Nat
  prod : Nat → Nat → A.M
  cnt : Nat → A.M → A.M → Nat
  inc : ∀ i, i < n → cut i < cut (i+1)
  unit : ∀ i, i ≤ n → prod i i = A.one
  mul : ∀ {i j l}, i ≤ j → j ≤ l → l ≤ n →
    A.mul (prod i j) (prod j l) = prod i l
  token : ∀ i, i < n → A.rank (prod i (i+1)) ≤ r
  color : ∀ i, i < n → A.rank (prod 0 (i+1)) = r
  zero : ∀ p x, cnt 0 p x = 0
  step : ∀ i, i < n → ∀ p x, A.sharp x ≠ x →
    (Returns (A := A) prod (i+1) p x → cnt (i+1) p x = cnt i p x + 1) ∧
    (¬Returns (A := A) prod (i+1) p x → cnt (i+1) p x = cnt i p x)

def uniformBound (A : Alg X) (k h : Nat) :=
  spanBound k h (A.elts.elems.length * (A.elts.elems.length + 1))

namespace Block
variable {A : Alg X} {r : Nat} (B : Block A r)

def Covered {s : Nat → X} {K : Nat} (C : Cheap A s K) : Prop :=
  ∀ i, i < B.n → C.has (B.cut i) (B.cut (i+1)) (B.prod i (i+1))

def Bounded {s : Nat → X} {low : Nat → Prop} (R : Real A s low) (h : Nat) : Prop :=
  ∀ i, i < B.n → R.ok (B.cut i) (B.cut (i+1)) (B.prod i (i+1)) h

def Capped (k : Nat) : Prop :=
  ∀ p x, A.sharp x ≠ x → B.cnt B.n p x ≤ k+1

end Block
end Index.Sharp
