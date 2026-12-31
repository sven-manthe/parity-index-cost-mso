import Cost.MachineInputs

/-! A deterministic fresh scan at each live round. Its state listing
and transition function depend on the fixed machine and the scanner
for the initial tape prefixes. These constructions operate on the
round representation of trees. -/
namespace Cost.Machine
open Row

def Scanner.every {α : Type} (f : α → Bool) : Scanner α where
  S := Bool
  states := .bool
  eq := inferInstance
  init := true
  step ok a := ok && f a
  final := id

theorem Scanner.every_iff {α : Type} (f : α → Bool) (u : Nat → α) (L : Nat) :
    (every f).Accepts u L ↔ ∀ i < L, f (u i) = true := by
  change (every f).scan u L = true ↔ _
  induction L with
  | zero => simp [scan,every]
  | succ L ih =>
    rw [scan,Nat.forall_lt_succ_right]
    change ((every f).scan u L && f (u L)) = true ↔ _
    exact (Iff.of_eq (Bool.and_eq_true _ _)).trans (and_congr ih Iff.rfl)

namespace TM
variable (p : List Pilot.Op) (m : Nat)

def tracks (a : Letter p m) :=
  ((system p m).first a, (system p m).second a)

def initialLetter (a b : Bool) : Letter p m :=
  column p m (start p m a.toNat b.toNat) 0

theorem column_start (x j h : Nat) : column p m (start p m x j) h =
    initialLetter p m (decide (h < x)) (decide (h < j)) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [initialLetter,column,start,Pilot.encode,Pilot.unary]
  by_cases a : i.val = 0
  · by_cases lt : h < x <;> simp [a,lt] <;> omega
  · by_cases b : i.val = 1
    · by_cases lt : h < j <;> simp [b,lt] <;> omega
    · simp [a,b]

def shape (a : Letter p m) : Bool :=
  letI := letterEq p m
  decide (a = initialLetter p m (tracks p m a).1 (tracks p m a).2)

theorem shape_iff (a : Letter p m) :
    shape p m a = true ↔ a = initialLetter p m (tracks p m a).1 (tracks p m a).2 := by
  simp [shape]

def initial (A : Scanner (Bool × Bool)) : Scanner (Letter p m) :=
  (Scanner.every (shape p m)).both (A.pull (tracks p m))

variable {A : Scanner (Bool × Bool)} {E : Inputs}

theorem initial_iff (paired : Paired E A) (v : Track (Letter p m)) (L : Nat) :
    (initial p m A).Accepts (data v) L ↔
      ∃ x j, E x j ∧ Initial (system p m) x j L v := by
  rw [initial,Scanner.both_iff,Scanner.every_iff,Scanner.pull_iff,paired]
  constructor
  · rintro ⟨form,x,j,e,input⟩
    refine ⟨x,j,e,fun h hl => ?_⟩
    have eq := (shape_iff ..).mp (form h hl)
    rw [input h hl] at eq
    exact eq.trans (column_start p m x j h).symm
  · rintro ⟨x,j,e,init⟩
    have bits (i : Nat) (il : i < L) :
        tracks p m (data v i) = (decide (i < x),decide (i < j)) := by
      rw [tracks,init i il,(system p m).init_first,(system p m).init_second]
    refine ⟨fun i il => (shape_iff ..).mpr ?_,x,j,e,bits⟩
    rw [bits i il,init i il]
    exact column_start p m x j i

def row (A : Scanner (Bool × Bool)) (res : Bool) : Scanner (Pair (Letter p m)) :=
  (Clock.scanner (active p m) res).both
    (if res then (initial p m A).pull (fun a => a.2.1)
     else (window p m).pull (fun a => (a.1.1,a.2.1)))

theorem row_iff (paired : Paired E A) (res : Bool)
    (u v : Track (Letter p m)) (L : Nat) :
    (row p m A res).Accepts (zip u v) L ↔ Good (system p m) E L u v res := by
  rw [row,Scanner.both_iff]
  cases res with
  | true =>
    rw [Clock.restart_iff,ite_eq_left rfl,Scanner.pull_iff]
    change (_ ∧ (initial p m A).Accepts (data v) L) ↔ _
    rw [initial_iff p m paired]
    exact ⟨fun ⟨⟨a,b,t⟩,init⟩ => ⟨a,fun _ => ⟨b,t,init⟩,by simp⟩,
      fun ok => ⟨⟨ok.active,(ok.restart rfl).1,(ok.restart rfl).2.1⟩,(ok.restart rfl).2.2⟩⟩
  | false =>
    rw [Clock.ordinary_iff,ite_eq_right (by decide),Scanner.pull_iff]
    change (_ ∧ (window p m).Accepts (fun i => (data u i,data v i)) L) ↔ _
    rw [window_iff]
    exact ⟨fun ⟨⟨a,b⟩,win⟩ => ⟨a,by simp,fun _ => ⟨b,win⟩⟩,
      fun ok => ⟨⟨ok.active,(ok.ordinary rfl).1⟩,(ok.ordinary rfl).2⟩⟩

/-- The scanner is started afresh, with the restart bit given by
the round. No vertical comparison or recurrence check is performed. -/
def Scanned (A : Scanner (Bool × Bool))
    (T : Tree (Letter p m × Bool)) (restart : Addr → Bool) :=
  restart [] = true ∧ ∀ r, Live T r →
    (row p m A (restart r)).Accepts (zip (T.bot r) (T.top r)) (T.len r)

theorem scanned_iff (paired : Paired E A) (T : Tree (Letter p m × Bool))
    (restart : Addr → Bool) :
    Scanned p m A T restart ↔ Domain (system p m) T restart E := by
  constructor
  · rintro ⟨root,scan⟩
    exact ⟨root,fun r h => (row_iff p m paired ..).mp (scan r h)⟩
  · intro dom
    exact ⟨dom.root,fun r h => (row_iff p m paired ..).mpr (dom.rows r h)⟩

theorem single_domain (x : Nat) (T : Tree (Letter p m × Bool)) (restart : Addr → Bool) :
    Scanned p m (Unary.singles x) T restart ↔ Domain (system p m) T restart (singleton x) :=
  scanned_iff p m (Unary.singles_iff x) T restart

theorem fiber_domain (x : Nat) (T : Tree (Letter p m × Bool)) (restart : Addr → Bool) :
    Scanned p m (Unary.fibers x) T restart ↔ Domain (system p m) T restart (fiber x) :=
  scanned_iff p m (Unary.fibers_iff x) T restart

end TM
end Cost.Machine
