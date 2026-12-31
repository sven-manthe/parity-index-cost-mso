import Cost.AlternatingB

/-! Alternating S in disjunctive normal form. At a threshold k,
the maximizing player must win parity and every check must read
strictly more than k. An unlisted reply is a successful exit,
a listed reply with even one small check is a losing exit.
The extra move slot can be disabled. -/
namespace Cost
open Index Index.Factor

structure AlternatingS (l : Nat) where
  Q : Type
  D : Type
  states : Listing Q
  replies : Listing D
  stateEq : DecidableEq Q
  root : Q
  defaultD : D
  actions : Nat
  digits : Nat
  bound : Nat
  enabled : Fin l → Q → Fin (actions+1) → Bool
  offered : Fin l → Q → Fin (actions+1) → D → Bool
  dir : Fin l → Q → Fin (actions+1) → D → Bool
  target : Fin l → Q → Fin (actions+1) → D → Q
  color : Fin l → Q → Fin (actions+1) → D → Fin (bound+1)
  ops : Fin l → Q → Fin (actions+1) → D → Fin digits → SOp

namespace AlternatingS
variable {l : Nat} (A : AlternatingS l)
abbrev U := Fin (A.actions+1)
abbrev C := Fin A.digits
abbrev Count := A.C → Nat
abbrev V := (Addr × A.Q) × Fin (A.bound+1) × A.Count

def start : A.V := (([],A.root),0,fun _ => 0)

variable (t : InputTree l)
def op (v : A.V) := A.ops (t v.1.1) v.1.2
def listed (v : A.V) (a : A.U) (d : A.D) := A.offered (t v.1.1) v.1.2 a d = true

def next (v : A.V) (a : A.U) (d : A.D) : A.V :=
  ((v.1.1 ++ [A.dir (t v.1.1) v.1.2 a d], A.target (t v.1.1) v.1.2 a d),
    A.color (t v.1.1) v.1.2 a d,fun c => Sharp.advance (A.op t v a d c) (v.2.2 c))

def board : Pair.Game where
  V := A.V
  U := A.U
  D := A.D
  defaultD := A.defaultD
  legal v a := A.enabled (t v.1.1) v.1.2 a = true
  next := A.next t
  pr _ v := v.2.1.val

variable (k : Nat)
def large (v : A.V) (a : A.U) (d : A.D) :=
  ∀ c, A.op t v a d c = .checkReset → k < v.2.2 c

def exits : (A.board t).Exit where
  stop v a d := ¬ (A.listed t v a d ∧ A.large t k v a d)
  ok v a d := ¬ A.listed t v a d

def high := (A.board t).win (A.exits t k) A.start

theorem solved : (A.board t).Solved (A.exits t k) :=
  (A.board t).solved _ (fun _ => A.bound+1) (fun v _ _ _ _ _ => v.2.1.isLt)

end AlternatingS
end Cost
