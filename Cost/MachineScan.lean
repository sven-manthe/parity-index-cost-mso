import Cost.MachinePilot

/-! Effective deterministic scans of one finite row.
The state types have explicit finite listings. Inputs are streams and
a length L, and only the first L letters are consumed. -/
namespace Cost.Machine
open Index

structure Scanner (α : Type) where
  S : Type
  states : Listing S
  eq : DecidableEq S
  init : S
  step : S → α → S
  final : S → Bool

namespace Scanner
variable {α β : Type} (A : Scanner α)

def scan (w : Nat → α) : Nat → A.S
  | 0 => A.init
  | i+1 => A.step (scan w i) (w i)

def Accepts (w : Nat → α) (L : Nat) := A.final (A.scan w L) = true

def pull (f : β → α) : Scanner β where
  S := A.S
  states := A.states
  eq := A.eq
  init := A.init
  step q a := A.step q (f a)
  final := A.final

theorem pull_iff (f : β → α) (w : Nat → β) (L : Nat) :
    (A.pull f).Accepts w L ↔ A.Accepts (fun i => f (w i)) L := by
  have eq : (A.pull f).scan w L = A.scan (fun i => f (w i)) L := by
    induction L with
    | zero => rfl
    | succ i ih => rw [scan,scan,ih]; rfl
  unfold Accepts
  rw [eq]
  rfl

def both (B : Scanner α) : Scanner α where
  S := A.S × B.S
  states := A.states.prod B.states
  eq := by letI := A.eq; letI := B.eq; exact inferInstance
  init := (A.init,B.init)
  step q a := (A.step q.1 a,B.step q.2 a)
  final q := A.final q.1 && B.final q.2

theorem both_iff (B : Scanner α) (w : Nat → α) (L : Nat) :
    (A.both B).Accepts w L ↔ A.Accepts w L ∧ B.Accepts w L := by
  have eq : (A.both B).scan w L = (A.scan w L,B.scan w L) := by
    induction L with
    | zero => rfl
    | succ i ih => rw [scan,scan,scan,ih]; rfl
  unfold Accepts
  rw [eq]
  exact Iff.of_eq (Bool.and_eq_true _ _)

end Scanner

namespace TM
variable (p : List Pilot.Op) (m : Nat)

def bitsList : Listing (Bits m) := Listing.arr _ (.prod .bool .bool)

local instance bitsDec : DecidableEq (Bits m) := Listing.decFunc (.fin _)

def letterEq : DecidableEq (Letter p m) := inferInstance

abbrev Window := Option (Letter p m × Option (Bits m) × Bits m × Bits m × Bool)

/-- Retain the initial letter, the two most recent bottom columns,
the latest top column, and the result of the completed checks. -/
def updateWindow : Window p m → Letter p m × Letter p m → Window p m
  | none,(u,v) => some (u,none,u.2,v.2,active p m u && decide (v.1.val = nextPC p m u))
  | some (a,b,c,d,ok),(u,v) => some (a,some c,u.2,v.2,
      ok && decide (u.1 = a.1 ∧ v.1.val = nextPC p m a ∧ d = forecast p m a b c u.2))

def window : Scanner (Letter p m × Letter p m) where
  S := Window p m
  states :=
    let b := bitsList m
    ((alphabet p m).prod (b.option.prod (b.prod (b.prod .bool)))).option
  eq := inferInstance
  init := none
  step := updateWindow p m
  final s := match s with
    | none => false
    | some (_,_,_,_,ok) => ok

variable (u v : Nat → Letter p m)

theorem test_succ (L : Nat) :
    test p m (L+2) u v ↔ test p m (L+1) u v ∧
      (u (L+1)).1 = (u 0).1 ∧ (v (L+1)).1.val = nextPC p m (u 0) ∧
      (v L).2 = forecast p m (u 0) (before p m u L) (u L).2 (u (L+1)).2 := by
  unfold test
  simp only [Nat.succ_lt_succ_iff]
  rw [Nat.forall_lt_succ_right,Nat.forall_lt_succ_right (n := L)
    (p := fun h => (v h).2 = forecast p m (u 0) (before p m u h) (u h).2 (u (h+1)).2)]
  simp only [Nat.succ_le_succ_iff,Nat.zero_le,true_and]
  constructor
  · rintro ⟨a,⟨b,c,d⟩,e,f⟩
    exact ⟨⟨a,b,e⟩,c,d,f⟩
  · rintro ⟨⟨a,b,e⟩,c,d,f⟩
    exact ⟨a,⟨b,c,d⟩,e,f⟩

theorem window_scan (L : Nat) :
    ∃ ok, (window p m).scan (fun i => (u i,v i)) (L+1) =
      some (u 0,before p m u L,(u L).2,(v L).2,ok) ∧ (ok = true ↔ test p m (L+1) u v) := by
  induction L with
  | zero =>
    refine ⟨active p m (u 0) && decide ((v 0).1.val = nextPC p m (u 0)),rfl,?_⟩
    simp [test]
  | succ L ih =>
    obtain ⟨ok,eq,valid⟩ := ih
    rw [Scanner.scan,eq]
    refine ⟨ok && decide ((u (L+1)).1 = (u 0).1 ∧ (v (L+1)).1.val = nextPC p m (u 0) ∧
      (v L).2 = forecast p m (u 0) (before p m u L) (u L).2 (u (L+1)).2),rfl,?_⟩
    rw [Bool.and_eq_true,valid,decide_eq_true_eq,test_succ]

theorem window_iff (L : Nat) :
    (window p m).Accepts (fun i => (u i,v i)) L ↔ test p m L u v := by
  cases L with
  | zero => simp [Scanner.Accepts,Scanner.scan,window,test]
  | succ L =>
    obtain ⟨ok,eq,h⟩ := window_scan p m u v L
    rw [Scanner.Accepts,eq]
    exact h

end TM
end Cost.Machine
