import Cost.MachineView

/-! Two first-order names and five set names. The unary syntax is
expanded into ordinary first-order formulas with variable reuse.
A context is built by extending exactly one hole. -/
namespace Cost.Machine.Shape.Five
open Row.Binary

inductive Name where
  | input | choice | query | path | size
deriving DecidableEq

abbrev Env := Name → Bits

def assign (T X U P Z : Bits) : Env
  | .input => T
  | .choice => X
  | .query => U
  | .path => P
  | .size => Z

inductive FO where
  | member (n : Name) (x : Bool)
  | successor (d x y : Bool)
  | neg (a : FO)
  | conj (a b : FO)
  | ex (x : Bool) (a : FO)
deriving DecidableEq

def FO.eval (V : Env) (ρ : Bool → Address) : FO → Prop
  | .member n x => V n (ρ x) = true
  | .successor d x y => ρ y = ρ x ++ [d]
  | .neg a => ¬ a.eval V ρ
  | .conj a b => a.eval V ρ ∧ b.eval V ρ
  | .ex x a => ∃ u, a.eval V (fun y => if y = x then u else ρ y)

inductive Unary where
  | member (n : Name)
  | root
  | neg (a : Unary)
  | conj (a b : Unary)
  | next (d : Bool) (a : Unary)
  | somewhere (a : Unary)
deriving DecidableEq

namespace Unary

def eval (V : Env) (u : Address) : Unary → Prop
  | .member n => V n u = true
  | .root => u = []
  | .neg a => ¬ a.eval V u
  | .conj a b => a.eval V u ∧ b.eval V u
  | .next d a => a.eval V (u ++ [d])
  | .somewhere a => ∃ v, a.eval V v

def compile (x : Bool) : Unary → FO
  | .member n => .member n x
  | .root => .conj (.neg (.ex (!x) (.successor false (!x) x)))
      (.neg (.ex (!x) (.successor true (!x) x)))
  | .neg a => .neg (a.compile x)
  | .conj a b => .conj (a.compile x) (b.compile x)
  | .next d a => .ex (!x) (.conj (.successor d x (!x)) (a.compile (!x)))
  | .somewhere a => .ex (!x) (a.compile (!x))

theorem root_iff (u : Address) :
    (¬ ∃ v, u = v ++ [false]) ∧ (¬ ∃ v, u = v ++ [true]) ↔ u = [] := by
  induction u using snoc_induction with
  | root => simp
  | child u d _ => cases d <;> simp

theorem correct (F : Unary) (V : Env) (ρ : Bool → Address) (x : Bool) :
    (F.compile x).eval V ρ ↔ F.eval V (ρ x) := by
  induction F generalizing ρ x with
  | member => rfl
  | root =>
    simp only [compile,FO.eval,eval]
    rw [← root_iff]
    cases x <;> simp
  | neg a ih => simp only [compile,FO.eval,eval,ih]
  | conj a b i j => simp only [compile,FO.eval,eval,i,j]
  | somewhere a ih => simp only [compile,FO.eval,eval,ih,↓reduceIte]
  | next d a ih =>
    cases x <;> simp [compile,FO.eval,eval,ih]

def close (F : Unary) : FO := .ex false (.conj (root.compile false) (F.compile false))

theorem closed (F : Unary) (V : Env) (ρ : Bool → Address) :
    F.close.eval V ρ ↔ F.eval V [] := by
  simp [close,FO.eval,correct,eval]

def disj (F H : Unary) : Unary := .neg (.conj F.neg H.neg)
def implies (F H : Unary) : Unary := .neg (.conj F H.neg)
def everywhere (F : Unary) : Unary := .neg (.somewhere F.neg)

@[simp] theorem disj_eval (V : Env) (u : Address) (F H : Unary) :
    (F.disj H).eval V u ↔ F.eval V u ∨ H.eval V u := by
  classical
  simp [disj,eval,Classical.or_iff_not_imp_left]

@[simp] theorem implies_eval (V : Env) (u : Address) (F H : Unary) :
    (F.implies H).eval V u ↔ (F.eval V u → H.eval V u) := by
  classical
  simp [implies,eval]

@[simp] theorem everywhere_eval (V : Env) (u : Address) (F : Unary) :
    F.everywhere.eval V u ↔ ∀ v, F.eval V v := by
  classical
  simp [everywhere,eval]

end Unary

/-- Syntactic contexts, each with a single occurrence of the hole. -/
inductive Context where
  | hole
  | neg (K : Context)
  | conj (F : Unary) (K : Context)
  | next (d : Bool) (K : Context)
  | somewhere (K : Context)
deriving DecidableEq

namespace Context

def fill (F : Unary) : Context → Unary
  | .hole => F
  | .neg K => .neg (K.fill F)
  | .conj H K => .conj H (K.fill F)
  | .next d K => .next d (K.fill F)
  | .somewhere K => .somewhere (K.fill F)

def iter (K : Context) (F : Unary) : Nat → Unary
  | 0 => F
  | n+1 => K.fill (K.iter F n)

def disj (F : Unary) (K : Context) := neg (conj F.neg K.neg)
def implies (F : Unary) (K : Context) := neg (conj F K.neg)
def everywhere (K : Context) := neg (somewhere K.neg)

end Context

def Sentence (Φ C : Context) (B : Unary) (n : Nat) :=
  ∃ b, ∀ T, ∃ X, ∀ U, ∃ P Z,
    (Φ.fill (C.iter B n)).close.eval (assign T X U P Z) (fun _ => []) ∧
      AtMost (fun u => Z u = true) b

end Cost.Machine.Shape.Five
