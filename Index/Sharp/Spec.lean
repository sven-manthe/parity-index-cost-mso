import Index.FiniteWords
import Index.Lineage

/-! Interface between finite path profiles and the streaming construction. -/
namespace Index.Sharp

structure Alg (X : Type) where
  M : Type
  eq : DecidableEq M
  elts : Listing M
  one : M
  mul : M → M → M
  sharp : M → M
  letter : X → M
  signal : M → M → Bool
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul one a = a
  right : ∀ a, mul a one = a
  sh_left : ∀ e, mul e e = e → mul (sharp e) e = sharp e
  sh_right : ∀ e, mul e e = e → mul e (sharp e) = sharp e
  sh_idem : ∀ e, mul e e = e → mul (sharp e) (sharp e) = sharp e

variable {X : Type}

structure Cheap (A : Alg X) (s : Nat → X) (K : Nat) where
  has : Nat → Nat → A.M → Prop
  color : Nat → Fin K
  hit : Nat → Prop
  often : Round.Often hit
  empty : ∀ i, has i i A.one
  letter : ∀ i, has i (i+1) (A.letter (s i))
  join : ∀ {i j l x y}, i ≤ j → j ≤ l → has i j x → has j l y → has i l (A.mul x y)
  trim : ∀ {i j l n e}, i < j → j < l → l < n →
    has i j e → has j l e → has l n e → color j = color l → has i n (A.sharp e)
  accept : ∀ {i j p x}, i < j → has 0 i p → has i j x → color i = color j →
    (∃ t, i ≤ t ∧ t < j ∧ hit t) → A.signal p x = true

inductive Pieces (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | single {i j} : i < j → R i j → Pieces R i j
  | cons {i j k} : i < j → R i j → Pieces R j k → Pieces R i k

structure Real (A : Alg X) (s : Nat → X) (low : Nat → Prop) where
  ok : Nat → Nat → A.M → Nat → Prop
  mono : ∀ {i j x b d}, b ≤ d → ok i j x b → ok i j x d
  empty : ∀ i, ok i i A.one 0
  letter : ∀ i, ok i (i+1) (A.letter (s i)) 1
  join : ∀ {i j l x y b d}, i ≤ j → j ≤ l → ok i j x b → ok j l y d →
    ok i l (A.mul x y) (b+d)
  trim : ∀ {i j p x b}, i ≤ j → A.mul x x = x → A.mul p x = p → ok i j p b →
    ok i j (A.mul p (A.sharp x)) b
  stable : ∀ {i j x b}, A.mul x x = x → A.sharp x = x →
    Pieces (fun u v => ok u v x b) i j → ok i j x (2*b)
  accept : ∀ {p x b d} (t : Nat → Nat), (∀ n, t n < t (n+1)) →
    A.signal p x = true → ok 0 (t 0) p b →
    (∀ n, ok (t n) (t (n+1)) x d) → low (b+2*d)

structure Model {l : Nat} (T : WordTable l) where
  alg : Alg (Fin l)
  bound : Nat → Nat
  cheap : ∀ {s b}, T.machine.low s b → Nonempty (Cheap alg s (bound b))
  real : ∀ s, Real alg s (T.machine.low s)

end Index.Sharp
