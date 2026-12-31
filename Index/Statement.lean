import Std

/-! The problem statement in terms of finite data. This file only
imports Std. A transition lists parent state, letter, left child,
right child. All states have exactly one priority. -/
namespace Index

structure Table (l : Nat) where
  states : Nat
  initial : List (Fin states)
  priority : Vector Nat states
  transitions : List (Fin states × Fin l × Fin states × Fin states)

namespace Table
variable {l : Nat}

/-- A tree is labelled at every finite string of left/right choices.
One state assignment must work for all infinite branches. -/
def accepts (A : Table l) (t : List Bool → Fin l) : Prop :=
  ∃ q : List Bool → Fin A.states,
    q [] ∈ A.initial ∧
    (∀ a, (q a, t a, q (a ++ [false]), q (a ++ [true])) ∈ A.transitions) ∧
    ∀ branch : Nat → Bool,
      let recurrent := fun d : Nat =>
        ∀ n : Nat, ∃ i ≥ n, A.priority.get (q ((List.range i).map branch)) = d
      ∃ d, recurrent d ∧ d % 2 = 0 ∧ ∀ e, recurrent e → e ≤ d

def inside (A : Table l) (lo width : Nat) :=
  ∀ q : Fin A.states, lo ≤ A.priority.get q ∧ A.priority.get q ≤ lo + width

def separates (B X Y : Table l) (lo width : Nat) :=
  B.inside lo width ∧ (∀ t, X.accepts t → B.accepts t) ∧
    (∀ t, B.accepts t → ¬Y.accepts t)

def equivalentIn (B X : Table l) (lo width : Nat) :=
  B.inside lo width ∧ ∀ t, B.accepts t ↔ X.accepts t

end Table
end Index
