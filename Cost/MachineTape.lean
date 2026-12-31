import PilotLists

/-! A finite numerical representation for head-relative tapes.
Both stacks admit implicit trailing blanks: the zero code exposes a
blank with zero tail. The representation need not be canonical. -/
namespace Cost.Machine.Sim
open Pilot

def bit (a : Nat) : Bool := decide (head a = 1)
@[simp] theorem head_pair (x y : Nat) : head (pair x y) = x := select_pair ..
@[simp] theorem tail_pair (x y : Nat) : tail (pair x y) = y := select_pair ..

def push (a : Nat) := pair 1 a

def ones : Nat → Nat
  | 0 => 0
  | n+1 => push (ones n)

theorem one_bit (n i : Nat) : bit (drop (ones n) i) = decide (i < n) := by
  induction n generalizing i with
  | zero => simp [ones,drop_zero,bit,head,select,total]
  | succ n ih =>
    cases i with
    | zero => simp [drop,ones,push,bit,head_pair]
    | succ i => simp [ones,drop_succ,push,tail_pair,ih]

structure Holds (a : Nat) (t : Tape) : Prop where
  pos : ∀ i : Nat, bit (drop (head a) i) = t i
  neg : ∀ i : Nat, bit (drop (tail a) i) = t (-1-i)

def unaryCode (n : Nat) := pair (ones n) 0

theorem unary_holds (n : Nat) : Holds (unaryCode n) (unary n) := by
  constructor
  · intro i
    rw [unaryCode,head_pair,one_bit]
    simp [unary]
  · intro i
    rw [unaryCode,tail_pair,drop_zero]
    have z : bit 0 = false := rfl
    rw [z]
    simp [unary]
    omega

def leftCode (a : Nat) := pair (pair (head (tail a)) (head a)) (tail (tail a))
def markCode (a : Nat) := pair (push (tail (head a))) (tail a)
def popCode (a : Nat) :=
  if bit (head a) then pair (tail (head a)) (pair 0 (tail a)) else a

variable {a : Nat} {t : Tape}

theorem Holds.read (h : Holds a t) : bit (head a) = t 0 := h.pos 0

theorem Holds.left (h : Holds a t) :
    Holds (leftCode a) (fun k => t (k-1)) := by
  constructor
  · intro i
    rw [leftCode,head_pair]
    cases i with
    | zero =>
      rw [drop,bit,head_pair]
      exact h.neg 0
    | succ i => simp [drop_succ,tail_pair,h.pos]
  · intro i
    rw [leftCode,tail_pair]
    simpa [drop_succ,show -1-(↑i+1 : Int) = -1-i-1 by omega] using h.neg (i+1)

theorem Holds.mark (h : Holds a t) :
    Holds (markCode a) (fun k => if k = 0 then true else t k) := by
  constructor
  · intro i
    rw [markCode,head_pair]
    cases i with
    | zero => simp [push,drop,bit,head_pair]
    | succ i =>
      rw [drop_succ,push,tail_pair,← drop_succ,h.pos]
      simp; omega
  · intro i
    rw [markCode,tail_pair,h.neg]
    simp [show (-1 : Int) - i ≠ 0 by omega]

theorem Holds.pop (h : Holds a t) :
    Holds (popCode a) (fun k =>
      if t 0 then (if k = -1 then false else t (k+1)) else t k) := by
  unfold popCode
  rw [h.read]
  cases t 0 with
  | false => exact h
  | true =>
    simp only [↓reduceIte]
    constructor
    · intro i
      rw [head_pair,← drop_succ,h.pos]
      simp [show (i : Int) ≠ -1 by omega]
    · intro i
      rw [tail_pair]
      cases i with
      | zero => simp [drop,bit,head_pair]
      | succ i =>
        rw [drop_succ,tail_pair,h.neg]
        simp [show -1-((i : Int)+1) ≠ -1 by omega,
          show -1-((i : Int)+1)+1 = -1-i by omega]

end Cost.Machine.Sim
