import Cost.ProjectionFixed
import PilotTrees
import PilotTabulate

/-! Primitive-recursive generation of the varying unary safety
scanner. The source machine and column alphabet are fixed. -/
set_option maxHeartbeats 500000

namespace Cost.Projection.Effective
open Index Pilot Pilot.Games
open Cost.Machine Cost.Machine.Shape

abbrev Root := ULift.{1} Nat
def env (x : Root) (_ : Nat) := x.down

theorem input : Builds env 1 ULift.down := by
  exact proj (i := 0) (by decide)

structure Scan {α : Type} (A : Root → Scanner α) where
  name : ∀ x, (A x).S → Nat
  present : Presents env 1 (fun x => (A x).states) name
  init : Builds env 1 (fun x => name x (A x).init)
  next : ∀ {Y : Type 1} {e : Y → Store} {n} (p : Y → Root), Access env 1 e n p →
    ∀ (a : α) (q : ∀ y, (A (p y)).S), Builds e n (fun y => name (p y) (q y)) →
      Builds e n (fun y => name (p y) ((A (p y)).step (q y) a))
  final : ∀ {Y : Type 1} {e : Y → Store} {n} (p : Y → Root), Access env 1 e n p →
    ∀ (q : ∀ y, (A (p y)).S), Builds e n (fun y => name (p y) (q y)) →
      Tests e n (fun y => (A (p y)).final (q y))

namespace Scan
variable {α β : Type}

def fixed (A : Scanner α) : Scan (fun _ => A) :=
  letI := A.eq
  { name := fun _ => number A.states
    present := ⟨fun _ a b h => by
      have e : A.states.code a = A.states.code b := Fin.ext h
      simpa using congrArg A.states.read e,constant _⟩
    init := constant _
    next := by
      intro Y e n p _ a q hq
      exact ((constant (row A.states (fun u => number A.states (A.step u a)))).atIndex hq).congr
        (fun y => read_row A.states _ (q y))
    final := by
      intro Y e n p _ q hq
      exact ((constant (row A.states (fun u => (A.final u).toNat))).atIndex hq).congr
        (fun y => read_row A.states _ (q y)) }

def pull {A : Root → Scanner α} (P : Scan A) (f : β → α) :
    Scan (fun x => (A x).pull f) where
  name := P.name
  present := P.present
  init := P.init
  next p h a q hq := P.next p h (f a) q hq
  final p h q hq := P.final p h q hq

def both {A B : Root → Scanner α} (P : Scan A) (Q : Scan B) :
    Scan (fun x => (A x).both (B x)) where
  name x q := pair (P.name x q.1) (Q.name x q.2)
  present := P.present.prod Q.present
  init := P.init.pair Q.init
  next := by
    intro Y e n p h a q hq
    have left : Builds e n (fun y => P.name (p y) (q y).1) := hq.head.congr (by intro; simp [head,select_pair])
    have right : Builds e n (fun y => Q.name (p y) (q y).2) := hq.tail.congr (by intro; simp [tail,select_pair])
    exact (P.next p h a (fun y => (q y).1) left).pair
      (Q.next p h a (fun y => (q y).2) right)
  final := by
    intro Y e n p h q hq
    have left : Builds e n (fun y => P.name (p y) (q y).1) := hq.head.congr (by intro; simp [head,select_pair])
    have right : Builds e n (fun y => Q.name (p y) (q y).2) := hq.tail.congr (by intro; simp [tail,select_pair])
    exact (P.final p h (fun y => (q y).1) left).both
      (Q.final p h (fun y => (q y).2) right)

private theorem bools : Presents env 1 (fun _ => Listing.bool) (fun _ => Bool.toNat) :=
  ⟨fun _ a b h => by cases a <;> cases b <;> simp_all,constant _⟩

def unary : Scan (fun x => Unary.fixed x.down) where
  name _ q := pair q.1.val q.2.toNat
  present := (Tree.Joint.finite input.succ).prod bools
  init := input.pair (constant 1)
  next := by
    intro Y e n p h a q hq
    have count : Builds e n (fun y => (q y).1.val) :=
      hq.head.congr (by intro; simp [head,select_pair])
    have valid : Tests e n (fun y => (q y).2) :=
      hq.tail.congr (by intro; simp [tail,select_pair])
    have pos : Tests e n (fun y => decide (0 < (q y).1.val)) :=
      ((constant 1).le count).congr (by intro; rfl)
    cases a
    · exact (count.sub (constant 1)).pair ((pos.neg.both valid).congr (by
        intro y
        change ((!decide (0 < (q y).1.val)) && (q y).2).toNat =
          ((q y).2 && decide (false = decide (0 < (q y).1.val))).toNat
        cases decide (0 < (q y).1.val) <;> simp))
    · exact (count.sub (constant 1)).pair ((pos.both valid).congr (by
        intro y
        change (decide (0 < (q y).1.val) && (q y).2).toNat =
          ((q y).2 && decide (true = decide (0 < (q y).1.val))).toNat
        cases decide (0 < (q y).1.val) <;> simp))
  final := by
    intro Y e n p h q hq
    change Tests e n (fun y => (q y).2)
    exact hq.tail.congr (by intro; simp [tail,select_pair])

def singles : Scan (fun x => Unary.singles x.down) :=
  (unary.pull Prod.fst).both ((fixed (Unary.fixed 0)).pull Prod.snd)

variable (p : List Pilot.Op) (m : Nat)

def yesRows : Scan (fun x => singlesScans p m x.down true) := by
  let Left := fixed (Clock.scanner (TM.active p m) true)
  let Right := ((fixed (Scanner.every (TM.shape p m))).both (singles.pull (TM.tracks p m))).pull
    (fun a : Pair (TM.Letter p m) => a.2.1)
  exact Left.both Right

def noRows : Scan (fun x => singlesScans p m x.down false) :=
  fixed ((Clock.scanner (TM.active p m) false).both
    ((TM.window p m).pull (fun a : Pair (TM.Letter p m) => (a.1.1,a.2.1))))

end Scan
end Cost.Projection.Effective
