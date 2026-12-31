import Cost.MachineDomain

/-! Materialize the row scanners as finite arrays. The size of the
alphabet is independent of the two unary inputs. -/
namespace Cost.Machine
open Index Row

structure DFA (n : Nat) where
  states : Nat
  init : Fin states
  transition : Vector (Vector (Fin states) n) states
  final : Vector Bool states

variable {α : Type} {n : Nat} (D : DFA n)

def DFA.scan (w : Nat → Fin n) : Nat → Fin D.states
  | 0 => D.init
  | h+1 => D.transition[(scan w h).val][(w h).val]

def DFA.Accepts (w : Nat → Fin n) (L : Nat) := D.final[(D.scan w L).val] = true

def encode [DecidableEq α] (ls : Listing α) (a : α) : Fin ls.elems.length :=
  ⟨ls.elems.idxOf a, List.idxOf_lt_length_of_mem (ls.covers a)⟩

def decode (ls : Listing α) (i : Fin ls.elems.length) := ls.elems[i.val]

theorem decode_encode [DecidableEq α] (ls : Listing α) (a : α) :
    decode ls (encode ls a) = a := List.getElem_idxOf _

namespace Scanner
variable (A : Scanner α) (ls : Listing α)

def number (s : A.S) := @encode _ A.eq A.states s

def table : DFA ls.elems.length where
  states := A.states.elems.length
  init := A.number A.init
  transition := Vector.ofFn fun i => Vector.ofFn fun j =>
    A.number (A.step (decode A.states i) (decode ls j))
  final := Vector.ofFn fun i => A.final (decode A.states i)

theorem read (s : A.S) : decode A.states (A.number s) = s :=
  @decode_encode _ A.eq A.states s

theorem table_iff [DecidableEq α] (w : Nat → α) (L : Nat) :
    (A.table ls).Accepts (fun i => encode ls (w i)) L ↔ A.Accepts w L := by
  have eq : (A.table ls).scan (fun i => encode ls (w i)) L = A.number (A.scan w L) := by
    induction L with
    | zero => rfl
    | succ i ih =>
      simp only [DFA.scan,scan,ih]
      simp only [table, Vector.getElem_ofFn, Fin.eta, read,decode_encode]
  simp only [DFA.Accepts,eq,Accepts]
  simp only [table,Vector.getElem_ofFn,Fin.eta,read]

end Scanner

namespace TM
variable (p : List Pilot.Op) (m : Nat)

def pairs : Listing (Pair (Letter p m)) :=
  let track := (alphabet p m).prod .bool
  track.prod track

def tables (A : Scanner (Bool × Bool)) (res : Bool) : DFA (pairs p m).elems.length :=
  (row p m A res).table (pairs p m)

def TableDomain (A : Scanner (Bool × Bool))
    (T : Tree (Letter p m × Bool)) (restart : Addr → Bool) :=
  letI := letterEq p m
  restart [] = true ∧ ∀ r, Live T r →
    (tables p m A (restart r)).Accepts
      (fun h => encode (pairs p m) (T.bot r h,T.top r h)) (T.len r)

theorem table_domain {E : Inputs} {A : Scanner (Bool × Bool)}
    (paired : Paired E A) (T : Tree (Letter p m × Bool)) (restart : Addr → Bool) :
    TableDomain p m A T restart ↔ Domain (system p m) T restart E := by
  letI := letterEq p m
  rw [← scanned_iff p m paired]
  apply and_congr Iff.rfl
  exact forall_congr' fun r => forall_congr' fun _ =>
    Scanner.table_iff (row p m A (restart r)) (pairs p m) (zip (T.bot r) (T.top r)) _

end TM
end Cost.Machine
