import Cost.ProjectionEffectiveScan

namespace Cost.Projection.Effective
open Index Pilot Pilot.Games
open Cost.Machine Cost.Machine.Shape

structure SafetyCode {α : Type} (A : Root → Safety α) where
  name : ∀ x, (A x).S → Nat
  present : Presents env 1 (fun x => (A x).states) name
  init : Builds env 1 (fun x => name x (A x).init)
  next : ∀ {Y : Type 1} {e : Y → Store} {n} (p : Y → Root), Access env 1 e n p →
    ∀ (a : Symbol α) (d : Bool) (q : ∀ y, (A (p y)).S),
    Builds e n (fun y => name (p y) (q y)) →
      Builds e n (fun y => name (p y) ((A (p y)).next (q y) a d))
  check : ∀ {Y : Type 1} {e : Y → Store} {n} (p : Y → Root), Access env 1 e n p →
    ∀ (a : Symbol α) (q : ∀ y, (A (p y)).S), Builds e n (fun y => name (p y) (q y)) →
      Tests e n (fun y => (A (p y)).check (q y) a)

namespace SafetyCode
variable {α : Type}

def fixed (A : Safety α) : SafetyCode (fun _ => A) :=
  letI := A.eq
  { name := fun _ => number A.states
    present := ⟨fun _ a b h => by
      have e : A.states.code a = A.states.code b := Fin.ext h
      simpa using congrArg A.states.read e,constant _⟩
    init := constant _
    next := by
      intro Y e n p _ a d q hq
      exact ((constant (row A.states (fun u => number A.states (A.next u a d)))).atIndex hq).congr
        (fun y => read_row A.states _ (q y))
    check := by
      intro Y e n p _ a q hq
      exact ((constant (row A.states (fun u => (A.check u a).toNat))).atIndex hq).congr
        (fun y => read_row A.states _ (q y)) }

def both {A B : Root → Safety α} (P : SafetyCode A) (Q : SafetyCode B) :
    SafetyCode (fun x => (A x).both (B x)) where
  name x q := pair (P.name x q.1) (Q.name x q.2)
  present := P.present.prod Q.present
  init := P.init.pair Q.init
  next := by
    intro Y e n p h a d q hq
    have left : Builds e n (fun y => P.name (p y) (q y).1) := hq.head.congr
      (by intro; simp [head,select_pair])
    have right : Builds e n (fun y => Q.name (p y) (q y).2) := hq.tail.congr
      (by intro; simp [tail,select_pair])
    exact (P.next p h a d (fun y => (q y).1) left).pair
      (Q.next p h a d (fun y => (q y).2) right)
  check := by
    intro Y e n p h a q hq
    have left : Builds e n (fun y => P.name (p y) (q y).1) := hq.head.congr
      (by intro; simp [head,select_pair])
    have right : Builds e n (fun y => Q.name (p y) (q y).2) := hq.tail.congr
      (by intro; simp [tail,select_pair])
    exact (P.check p h a (fun y => (q y).1) left).both
      (Q.check p h a (fun y => (q y).2) right)

private theorem bools : Presents env 1 (fun _ => Listing.bool) (fun _ => Bool.toNat) :=
  ⟨fun _ a b h => by cases a <;> cases b <;> simp_all,constant _⟩

section
variable (A : Root → Scans α) (pos : Scan (fun x => A x true)) (neg : Scan (fun x => A x false))

def registerName (x : Root) (q : Register (A x)) : Nat :=
  pair q.1.toNat (pair q.2.1.toNat
    (pair (pos.name x q.2.2.1) (neg.name x q.2.2.2)))

theorem registerInit (f r : Bool) :
    Builds env 1 (fun x => registerName A pos neg x (initial (A x) f r)) :=
  (constant f.toNat).pair ((constant r.toNat).pair
    (pos.init.pair neg.init))

structure Registers {Y : Type 1} (e : Y → Store) (n : Nat) (x : Y → Root)
    (q : ∀ y, Register (A (x y))) : Prop where
  first : Tests e n (fun y => (q y).1)
  restart : Tests e n (fun y => (q y).2.1)
  yes : Builds e n (fun y => pos.name (x y) (q y).2.2.1)
  no : Builds e n (fun y => neg.name (x y) (q y).2.2.2)

private theorem registers {Y : Type 1} {e : Y → Store} {n} {x : Y → Root}
    {q : ∀ y, Register (A (x y))}
    (h : Builds e n (fun y => registerName A pos neg (x y) (q y))) : Registers A pos neg e n x q :=
  ⟨h.head.congr (by intro; simp [registerName,head,select_pair]),
    h.tail.head.congr (by intro; simp [registerName,head,tail,select_pair]),
    h.tail.tail.head.congr (by intro; simp [registerName,head,tail,select_pair]),
    h.tail.tail.tail.congr (by intro; simp [registerName,tail,select_pair])⟩

def rowSafety : SafetyCode (fun x : Root => scans (A x)) where
  name := registerName A pos neg
  present := bools.prod (bools.prod (pos.present.prod neg.present))
  init := registerInit A pos neg false false
  next := by
    intro Y e n x h a d q hq
    change Builds e n (fun y => registerName A pos neg (x y) (readRow (A (x y)) (q y) a d))
    have st := registers A pos neg hq
    cases d
    · cases a with
      | start => exact h (registerInit A pos neg true false)
      | row restart => exact h (registerInit A pos neg false restart)
      | cell first flag data =>
        exact (constant 0).pair (st.restart.pair
          ((pos.next x h data (fun y => (q y).2.2.1) st.yes).pair
            (neg.next x h data (fun y => (q y).2.2.2) st.no)))
      | _ => exact h (registerInit A pos neg false false)
    · cases a <;> exact h (registerInit A pos neg false false)
  check := by
    intro Y e n x h a q hq
    change Tests e n (fun y => endCheck (A (x y)) (q y) a)
    have st := registers A pos neg hq
    cases a with
    | row restart => exact st.first.neg.either (constant restart.toNat)
    | finish =>
      have yes := pos.final x h (fun y => (q y).2.2.1) st.yes
      have no := neg.final x h (fun y => (q y).2.2.2) st.no
      exact ((st.restart.ite (constant 1) yes).add (st.restart.ite (constant 0) no)).congr (by
        intro y
        cases e : (q y).2.1 <;> simp [e,endCheck])
    | _ => exact constant 1

end

variable (p : List Pilot.Op) (m : Nat)

def singles : SafetyCode (fun x : Root => safety (singlesScans p m x.down)) :=
  (fixed structural).both (rowSafety (fun x => singlesScans p m x.down) (Scan.yesRows p m) (Scan.noRows p m))

def fiberRows : Scan (fun x => TM.row p m (Unary.fibers x.down) true) := by
  let Left := Scan.fixed (Clock.scanner (TM.active p m) true)
  let inputs := (Scan.unary.pull Prod.fst).both ((Scan.fixed Unary.free).pull Prod.snd)
  let Right := ((Scan.fixed (Scanner.every (TM.shape p m))).both (inputs.pull (TM.tracks p m))).pull
    (fun a : Pair (TM.Letter p m) => a.2.1)
  exact Left.both Right

def fiberTables : SafetyCode (fun x : Root => safety (TM.row p m (Unary.fibers x.down))) :=
  (fixed structural).both (rowSafety (fun x => TM.row p m (Unary.fibers x.down)) (fiberRows p m) (Scan.noRows p m))

end SafetyCode
end Cost.Projection.Effective
