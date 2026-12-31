import Index.Sharp.Control
import Index.Sharp.UFacts

/-! A processor receives one nonempty interval per step. Only the proof
carries the absolute letter cuts. Its total summarizes the entire prefix.
The same invariant is used with either meaning of a token. -/
namespace Index.Sharp
variable {X : Type} {A : Alg X} {k : Nat}

inductive Mode (A : Alg X) (k : Nat) where
  | cheap {s : Nat → X} (C : Cheap A s k)
  | real {s : Nat → X} {low : Nat → Prop} (R : Real A s low)

namespace Mode

def Good (W : Mode A k) (i j : Nat) (x : A.M) (h : Nat) : Prop :=
  match W with
  | .cheap C => C.has i j x
  | .real R => R.ok i j x h

def Pending (W : Mode A k) {r} (B : Block A r) (h : Nat) : Prop :=
  match W with
  | .cheap C => B.Covered C
  | .real R => B.Bounded R h ∧ B.Capped k

def Accepts (W : Mode A k) (checks greedy : Prop) : Prop :=
  match W with
  | .cheap _ => checks
  | .real _ => greedy

def Outcome (W : Mode A k) (p : Nat → Nat) (bound : Nat) : Prop :=
  match W with
  | .cheap _ => ¬ MaxEven p
  | .real (low := low) _ => MaxEven p ∨ ∃ b ≤ bound, low b

variable {W : Mode A k} {i j l b d : Nat} {x y : A.M}

theorem Good.weaken (g : W.Good i j x b) (le : b ≤ d) : W.Good i j x d := by
  cases W with
  | cheap => exact g
  | real R => exact R.mono le g

theorem Good.join (g : W.Good i j x b) (g' : W.Good j l y d)
    (ij : i ≤ j) (jl : j ≤ l) : W.Good i l (A.mul x y) (b+d) := by
  cases W with
  | cheap C => exact C.join ij jl g g'
  | real R => exact R.join ij jl g g'

theorem Outcome.change {p q : Nat → Nat} (o : W.Outcome p b)
    (eq : MaxEven p ↔ MaxEven q) (le : b ≤ d) : W.Outcome q d := by
  cases W with
  | cheap C => exact fun m => o (eq.mpr m)
  | real R =>
    rcases (show MaxEven p ∨ _ from o) with m|⟨a,ha,e⟩
    · exact Or.inl (eq.mp m)
    · exact Or.inr ⟨a,Nat.le_trans ha le,e⟩

theorem Accepts.imp {a b c d : Prop} (w : W.Accepts a b)
    (ac : a → c) (bd : b → d) : W.Accepts c d := by
  cases W
  · exact ac w
  · exact bd w
end Mode

structure Engine (A : Alg X) extends Trans A.M where
  total : Q → A.M
  safe : ∀ k q y v c, (step q y (greedy k q y v)).2.2 c = .checkReset → k < v c

namespace Engine
variable (D : Engine A)

structure State where
  time : Nat
  q : D.Q
  v : D.C → Nat

def init : D.State := ⟨0,D.start,fun _ => 0⟩

def Edge (W : Mode A k) (r h : Nat) (a b : D.State) (p : Nat) : Prop :=
  ∃ (y : A.M) (u : D.U), a.time < b.time ∧ A.rank y ≤ r ∧
    W.Good a.time b.time y h ∧
    W.Accepts (∀ c, (D.step a.q y u).2.2 c = .checkReset → k < a.v c)
      (u = D.greedy k a.q y a.v) ∧
    b.q = (D.step a.q y u).1 ∧
    (∀ c, b.v c = advance ((D.step a.q y u).2.2 c) (a.v c)) ∧
    p = (D.step a.q y u).2.1

inductive Reach (W : Mode A k) (r h : Nat) : D.State → Prop
  | init : Reach W r h D.init
  | next {a b p} : Reach W r h a → D.Edge W r h a b p → Reach W r h b

def emitBound (A : Alg X) (k h : Nat) := uniformBound A k h + h

def budget (A : Alg X) (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, h => budget A k r (emitBound A k h) + uniformBound A k h

structure Correct (W : Mode A k) (r h : Nat) : Prop where
  summarize : ∀ a, D.Reach W r h a → W.Good 0 a.time (D.total a.q) (budget A k r h)
  infinite : ∀ (a : Nat → D.State) (p : Nat → Nat), a 0 = D.init →
    (∀ i, D.Edge W r h (a i) (a (i+1)) (p i)) → W.Outcome p (3 * budget A k r h)

end Engine
end Index.Sharp
