import Index.Emitter

/-! Finite machine interfaces. The B word machine is relational and
uses a state assignment. For S machines one move fixes the successor
and the counter instructions. At a tree node one move fixes both
directions. All priority conventions are max-even. -/
namespace Index
open Factor

namespace Listing
variable {X Y : Type}
def prod (xs : Listing X) (ys : Listing Y) : Listing (X × Y) :=
  ⟨xs.elems.flatMap (fun x => ys.elems.map (fun y => (x,y))),
   fun p => List.mem_flatMap.mpr ⟨p.1,xs.covers _,List.mem_map.mpr ⟨p.2,ys.covers _,rfl⟩⟩⟩
def fin (n : Nat) : Listing (Fin n) := ⟨List.finRange n,List.mem_finRange⟩
def bool : Listing Bool := ⟨[false,true],by intro b; cases b <;> simp⟩
def arr (n : Nat) (xs : Listing X) : Listing (Fin n → X) :=
  ⟨Enumeration.functions xs.elems n,Enumeration.all_functions xs.covers⟩
end Listing

abbrev BOp := Greedy.Op

def bCount (op : Nat → BOp) : Nat → Nat
  | 0 => 0
  | n+1 => (op n).apply (bCount op n)

structure BWord (X : Type) where
  Q : Type
  C : Type
  states : Listing Q
  counters : Listing C
  initial : Q → Bool
  legal : Q → X → Q → Bool
  priority : Q → X → Q → Nat
  action : Q → X → Q → C → BOp

/-- All increments are checked immediately. Bounding all values at
cuts is equivalent, including the zero-check case. -/
def BWord.low {X : Type} (B : BWord X) (s : Nat → X) (h : Nat) :=
  ∃ q : Nat → B.Q, B.initial (q 0) ∧ (∀ i, B.legal (q i) (s i) (q (i+1)) = true) ∧
    MaxEven (fun i => B.priority (q i) (s i) (q (i+1))) ∧
    ∀ c n, bCount (fun i => B.action (q i) (s i) (q (i+1)) c) n ≤ h

inductive SOp where
  | hold | increment | clear | checkReset
deriving DecidableEq

def sCount (op : Nat → SOp) : Nat → Nat
  | 0 => 0
  | n+1 => match op n with
    | .hold => sCount op n
    | .increment => sCount op n + 1
    | .clear | .checkReset => 0

/-- A move can name an entire transition. A unique initial state
lets the current state be computed from the preceding input and moves. -/
structure SWord (X : Type) where
  states : Nat
  moves : Nat
  counters : Nat
  start : Fin states
  legal : Fin states → X → Fin moves → Bool
  next : Fin states → X → Fin moves → Fin states
  priority : Fin states → X → Fin moves → Nat
  action : Fin states → X → Fin moves → Fin counters → SOp

namespace SWord
variable {X : Type} (S : SWord X)
abbrev Out := Fin S.moves

def state (s : Nat → X) (u : Nat → S.Out) : Nat → Fin S.states
  | 0 => S.start
  | n+1 => S.next (state s u n) (s n) (u n)

def high (s : Nat → X) (u : Nat → S.Out) (k : Nat) :=
  let q := S.state s u
  (∀ i, S.legal (q i) (s i) (u i) = true) ∧
  MaxEven (fun i => S.priority (q i) (s i) (u i)) ∧
  ∀ c i, S.action (q i) (s i) (u i) c = .checkReset →
    k < sCount (fun j => S.action (q j) (s j) (u j) c) i

def historyDeterministic :=
  ∀ k, ∃ c, ∃ σ : List X → X → S.Out, ∀ s,
    (∃ u, S.high s u c) → S.high s (fun i => σ (Odd.pref s i) (s i)) k

def equivalent (B : BWord X) :=
  (∀ b, ∃ k, ∀ s, B.low s b → ¬∃ u, S.high s u k) ∧
  (∀ k, ∃ b, ∀ s, (¬∃ u, S.high s u k) → B.low s b)
end SWord

/-- A finite alphabet must support a computable equality test as
well as a listing. The input state and counter listings of BWord
suffice for tabulation since all tests use their elements as inputs. -/
structure WordConversion where
  convert : {X : Type} → [DecidableEq X] → Listing X → BWord X → SWord X
  correct : ∀ {X : Type} [DecidableEq X] (xs : Listing X) (B : BWord X),
    let S := convert xs B
    S.equivalent B ∧ S.historyDeterministic

end Index
