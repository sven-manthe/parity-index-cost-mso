import Cost.MachineBinary

/-! Explicit deterministic top-down binary safety tables. At each
state and input symbol the table gives a pass bit and two successors.
An empty move is represented by a false bit. -/
namespace Cost.Machine.Shape
open Index Row Row.Binary

structure Table (n : Nat) where
  states : Nat
  init : Fin states
  rows : Vector (Vector (Bool × Fin states × Fin states) n) states

variable {α : Type}

namespace Safety
variable (D : Safety α) (ls : Listing (Symbol α))

def number (s : D.S) := @Machine.encode _ D.eq D.states s

def table : Table ls.elems.length where
  states := D.states.elems.length
  init := D.number D.init
  rows := Vector.ofFn fun i => Vector.ofFn fun j =>
    let q := Machine.decode D.states i
    let a := Machine.decode ls j
    (D.check q a,D.number (D.next q a false),D.number (D.next q a true))

theorem read (q : D.S) : Machine.decode D.states (D.number q) = q :=
  @Machine.decode_encode _ D.eq D.states q

end Safety

variable [DecidableEq α] (ls : Index.Listing (Symbol α))

def Table.run (D : Table ls.elems.length) : Safety α where
  S := Fin D.states
  states := .fin _
  eq := inferInstance
  init := D.init
  check q a := (D.rows[q.val][(Machine.encode ls a).val]).1
  next q a d :=
    let b := D.rows[q.val][(Machine.encode ls a).val]
    if d then b.2.2 else b.2.1

theorem table_iff (D : Safety α) (t : Full α) :
    ((D.table ls).run ls).Accepts t ↔ D.Accepts t := by
  have inv (u : Address) : ((D.table ls).run ls).state t u = D.number (D.state t u) := by
    induction u using snoc_induction with
    | root => rfl
    | child u d ih =>
      rw [Safety.state_child,Safety.state_child,ih]
      cases d <;> simp only [Table.run,Safety.table,Vector.getElem_ofFn,Fin.eta,
        Safety.read,Machine.decode_encode] <;> rfl
  apply forall_congr'
  intro u
  rw [inv]
  simp only [Table.run,Safety.table,Vector.getElem_ofFn,Fin.eta,Safety.read,Machine.decode_encode]

namespace Domains
variable (p : List Pilot.Op) (m : Nat)

def symbols := alphabet (TM.alphabet p m)

def family (x : Nat) (free : Bool) :=
  if free then fibers p m x else singles p m x

/-- Executable table generator with the program and number of
work tapes fixed. Only x and the choice of family vary. -/
def domains (x : Nat) (free : Bool) : Table (symbols p m).elems.length :=
  (safety (family p m x free)).table (symbols p m)

def accepts (x : Nat) (free : Bool) (t : Full (TM.Letter p m)) :=
  letI := TM.letterEq p m
  ((domains p m x free).run (symbols p m)).Accepts t

theorem correct (x : Nat) (free : Bool) (t : Full (TM.Letter p m)) :
    accepts p m x free t ↔ (safety (family p m x free)).Accepts t := by
  letI := TM.letterEq p m
  exact table_iff (symbols p m) _ t

theorem encoded (x : Nat) (free : Bool) (T : Tree (TM.Letter p m × Bool))
    (a : Addr → Bool) (loc : Local T) :
    accepts p m x free (Shape.encode T a) ↔
      Domain (TM.system p m) T a (if free then fiber x else singleton x) := by
  rw [correct,encode_safety _ loc]
  cases free with
  | true => exact recognizes_fiber p m x T a
  | false => exact recognizes_single p m x T a

end Domains
end Cost.Machine.Shape
