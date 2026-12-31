import Cost.Row
import Cost.Tail

/-! Subdivision of the row game. A nonterminal round step performs
exactly one operation, followed by any finite number of forced skips.
A terminal segment has a fixed total price and no resets. -/
namespace Cost.Row
open Index.Round

variable {α : Type} {G : Game} (t : G.Tree)

def Fires (p : G.Pos) (a : G.Move) (o : Op) (q : G.Pos) :=
  ∃ d, Game.listed t p a d ∧ Game.op t p a d = o ∧ Game.dest t p a d = q

def Forced (p : G.Pos) (o : Op) (q : G.Pos) :=
  ∀ a, Fires t p a o q ∧ ∀ u v, Fires t p a u v → u = o ∧ v = q

inductive Skips (F : G.Pos → Prop) : G.Pos → Prop
  | here {p} (atEnd : F p) : Skips F p
  | step {p q} (first : Forced t p .skip q) (rest : Skips F q) : Skips F p

inductive Finish : G.Pos → Nat → Prop
  | done {p} (empty : ∀ a o q, ¬Fires t p a o q) : Finish p 0
  | skip {p q k} (edge : Forced t p .skip q) (rest : Finish q k) : Finish p k
  | pay {p q k} (edge : Forced t p .pay q) (rest : Finish q k) : Finish p (k+1)

inductive Bill (T : Tree α) (X : Deco) : Loc → Nat → Prop
  | length {r a} (sel : X r = .length) : Bill T X (.row r a) (T.len r)
  | stop : Bill T X .halt 0

variable (T : Tree α) (X : Deco)

def MatchAt (R : Loc → G.Pos → Prop) (read : G.Move → Bool) (l : Loc) (p : G.Pos) :=
  (∃ k, Bill T X l k ∧ Finish t p k) ∨
    ((∀ k, ¬Bill T X l k) ∧
     (∀ a o z, Step T X l (read a) o z → ∃ q, Fires t p a o q ∧ Skips t (R z) q) ∧
     (∀ a o q, Fires t p a o q → ∃ z, Step T X l (read a) o z ∧ Skips t (R z) q))

/-- The start node splits into two private states over the same row.
All reads of the higher bit on a forced move have identical effects. -/
structure Expansion (p₀ : G.Pos) where
  R : Loc → G.Pos → Prop
  enabled : ∀ p a, Game.legal t p a
  read : G.Move → Bool
  move : Bool → G.Move
  decode : ∀ a, read (move a) = a
  first : ∀ a name, ∃ q, Fires t p₀ a .skip q ∧ R (.row [] name) q
  only : ∀ a o q, Fires t p₀ a o q → o = .skip ∧ ∃ name, R (.row [] name) q
  matchAt : ∀ l p, R l p → MatchAt t T X R read l p

variable {t T X}

theorem Bill.price {b : Nat} (P : Plan T X b) {s : P.S} {k : Nat}
    (bill : Bill T X (P.loc s) k) : P.charge s + k ≤ b := by
  generalize eq : P.loc s = l at bill
  cases bill with
  | length sel => exact P.length _ _ _ eq sel
  | stop => exact P.cap _

theorem Bill.blocks {l o z a k} (bill : Bill T X l k) (step : Step T X l a o z) : False := by
  cases bill with
  | length sel => cases step with
    | enter test => simp [sel] at test
  | stop => cases step

end Cost.Row
