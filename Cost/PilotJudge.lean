import Cost.PilotValidate
import Cost.MachineHierarchy

/-! Helpers for turning a computation on a specified domain into a
total test, and for extracting a decision from tree languages. -/
namespace Cost.Computation
open Pilot Pilot.Finite Index
open scoped Classical
variable {X : Type 1} {e : X → Store} {n : Nat} {P Q : X → Prop}

theorem guarded (h : Judges e n P)
    (test : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      (∀ y, P (p y)) → Judges d m (fun y => Q (p y))) (dom : ∀ x, Q x → P x) :
    Judges e n Q := by
  let g x := decide (P x)
  let p : {x // g x = true} → X := Subtype.val
  have a : ∀ y, P (p y) := fun y => of_decide_eq_true y.property
  apply (mask (b := g) h (f := fun x => (decide (Q x)).toNat) (test p (restrict p) a)).congr
  intro x
  by_cases t : P x
  · simp [g,t]
  · have no := mt (dom x) t
    simp [g,t,no]

theorem some_le {z : X → Nat} (h : Builds e n z) (R : X → Nat → Prop)
    (test : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ a, Builds d m a → Judges d m (fun y => R (p y) (a y))) :
    Judges e n (fun x => ∃ j ≤ z x, R x j) := by
  have entries : Listed e n (fun x => (List.range (z x+1)).map id) := by
    simpa using Games.range h.succ
  apply judge (someTests (fun x => List.range (z x+1)) (fun _ => id)
    (fun x j => decide (R x j)) entries (fun p a j u => test p a j u))
  intro x
  simp [List.any_eq_true,Nat.lt_succ_iff]

variable {k : X → Nat} {R S : ∀ x, Pred (k x)}

theorem includeTest (a : Lang e n R) (b : Lang e n S) :
    Judges e n (fun x => ∀ t, R x t → S x t) := by
  obtain ⟨A,u,h⟩ := a
  obtain ⟨B,v,g⟩ := b
  apply (inclusion u v).congr
  intro x
  constructor
  · intro test t ht
    obtain ⟨s,e⟩ := Classical.axiomOfChoice (fun i => (letters (k x)).onto (t i))
    have same : read s = t := funext e
    rw [← same] at ht ⊢
    exact (g x _).mp (test s ((h x _).mpr ht))
  · exact fun test s hs => (g x _).mpr (test _ ((h x _).mp hs))

theorem closedTest (p : X → Syntax.Formula.Closed) (data : Builds e n (fun x => code (p x)))
    {b : X → Nat} (cap : Builds e n b) :
    Judges e n (fun x => (p x).eval (b x) Syntax.Formula.blank) := by
  apply (includeTest (Lang.bot (k := fun _ => 0) (constant 0)).neg
    (formula p data cap)).congr
  intro x
  have same (t : Track 0) : env t = Syntax.Formula.blank := by
    funext u i
    exact Fin.elim0 (variableIndex i)
  exact ⟨fun h => by
      have g := h (fun _ _ => false) (fun f => f)
      simpa only [sat,same] using g,
    fun h t _ => by simpa only [sat,same] using h⟩

theorem decide3 (R : Machine.Predicate)
    (program : ∀ {Y : Type 1} {d : Y → Store} {m} {z j k : Y → Nat},
      Builds d m z → Builds d m j → Builds d m k →
      Judges d m (fun y => R (z y) (j y) (k y))) : Machine.Decides R := by
  let Y := ULift.{1} (Nat × Nat × Nat)
  let E (y : Y) := Machine.Sim.testEnv y.down
  have a : Builds E 3 (fun x => x.down.1) :=
    (proj (i := 0) (by decide)).congr (by intro; rfl)
  have b : Builds E 3 (fun x => x.down.2.1) :=
    (proj (i := 1) (by decide)).congr (by intro; rfl)
  have c : Builds E 3 (fun x => x.down.2.2) :=
    (proj (i := 2) (by decide)).congr (by intro; rfl)
  have r := program a b c
  unfold Judges Tests at r
  exact (r.pull (d := Machine.Sim.testEnv) ULift.up
    (Nat.le_refl _) (by intro _ _ _; rfl)).machine

theorem decide1 (R : Machine.Problem)
    (program : ∀ {Y : Type 1} {d : Y → Store} {m} {z : Y → Nat},
      Builds d m z → Judges d m (fun y => R (z y))) : Machine.DecidableProblem R := by
  let E (y : ULift.{1} Nat) (_ : Nat) := y.down
  have a : Builds E 1 ULift.down := proj (i := 0) (by decide)
  have r := program a
  unfold Judges Tests at r
  exact (r.pull (d := fun y : Nat => fun _ => y) ULift.up
    (Nat.le_refl _) (by intro _ _ _; rfl)).machine

end Cost.Computation
