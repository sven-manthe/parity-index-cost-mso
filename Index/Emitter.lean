import Index.Automaton
import Index.Alphabet

/-! A finite generator of priority pairs, with silent search and padding. -/
namespace Index
open Factor

structure Listing (X : Type) where
  elems : List X
  covers : ∀ x, x ∈ elems

structure Emitter (X : Type) where
  Q : Type
  states : Listing Q
  initial : Q → Bool
  legal : Q → X → Q → Bool
  priority : Q → X → Q → Nat
  output : Q → X → Q → Option (Nat × Nat)

namespace Emitter
variable {X : Type} (E : Emitter X)
def path (s : Nat → X) (q : Nat → E.Q) :=
  E.initial (q 0) ∧ ∀ i, E.legal (q i) (s i) (q (i+1)) = true

def trace (s : Nat → X) (q : Nat → E.Q) (n : Nat) :=
  (List.range n).filterMap fun j => E.output (q j) (s j) (q (j+1))

def cap (G : Game) (s : Nat → X) (h : Nat) :=
  ∃ q, E.path s q ∧ MaxEven (fun i => E.priority (q i) (s i) (q (i+1))) ∧
    ∀ n, Word.low G h (E.trace s q n)
end Emitter
end Index
