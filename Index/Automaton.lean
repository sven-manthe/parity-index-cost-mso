import Index.Search

/-! Finite descriptions for nondeterministic max-even automata on
full ordered binary trees. A state assignment fixes whole transitions. -/
namespace Index
open Factor

abbrev InputTree (l : Nat) := Addr → Fin l
def MaxEven (p : Nat → Nat) :=
  ∃ e, e % 2 = 0 ∧ (∀ n, ∃ i ≥ n, p i = e) ∧ ∃ n, ∀ i ≥ n, p i ≤ e

structure Aut (l : Nat) where
  states : Nat
  initial : Fin states → Bool
  priority : Fin states → Nat
  delta : Fin l → Fin states → Fin states → Fin states → Bool

namespace Aut
variable {l : Nat} (A : Aut l)
abbrev Q := Fin A.states
abbrev Assignment := Addr → A.Q

def Legal (t : InputTree l) (ρ : A.Assignment) :=
  A.initial (ρ []) ∧ ∀ u, A.delta (t u) (ρ u) (ρ (u++[false])) (ρ (u++[true])) = true

def Accepting (t : InputTree l) (ρ : A.Assignment) :=
  A.Legal t ρ ∧ ∀ δ : Word.Ray, MaxEven (fun i => A.priority (ρ (Odd.pref δ i)))

def accepts (t : InputTree l) := ∃ ρ, A.Accepting t ρ
def inside (lo w : Nat) := ∀ q, lo ≤ A.priority q ∧ A.priority q ≤ lo+w

structure Guide (B : Aut l) where
  start : A.Q
  out : A.Q → Fin l → B.Q → B.Q → B.Q → Bool → A.Q

variable {A} {B : Aut l}

def Guided (g : A.Guide B) (t : InputTree l) (α : A.Assignment) (β : B.Assignment) :=
  α [] = g.start ∧ ∀ u d, α (u++[d]) =
    g.out (α u) (t u) (β u) (β (u++[false])) (β (u++[true])) d

def Correct (g : A.Guide B) :=
  ∀ t α β, B.Accepting t β → Guided g t α β → A.Accepting t α

def Guidable (A : Aut l) :=
  ∃ start : A.Q, A.initial start ∧ (∀ q, A.initial q → q = start) ∧
  ∀ B : Aut l, (∀ t, B.accepts t → A.accepts t) →
    ∃ g : A.Guide B, g.start = start ∧ Correct g
end Aut
end Index
