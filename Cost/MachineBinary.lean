import Cost.MachineComplete
import Cost.MachineCosts

/-! Completeness on the full binary input space, with the fixed
binary game and varying deterministic safety automata. Syntax and
the implementation of the ordinary MSO predicates are separate. -/
namespace Cost.Machine.Shape
open Row Row.Binary

variable {α : Type} [Inhabited α]

/-- On arbitrary guarded inputs the reset bits and row data can be
read back. Fields on unused addresses are immaterial. -/
theorem fixed_parse (t : Full α) (b : Nat) :
    FixedCost t b ↔ (RawGuard t → H (parse t) b) := by
  constructor
  · intro win gd
    have eq := reconstruct gd.1 gd.2.1
    have enc : FixedCost (encode (parse t) (starts t)) b := eq ▸ win
    exact (fixed_iff ..).mp enc ((raw_guard ..).mp (eq ▸ gd))
  · intro h gd
    exact ⟨_,_,reconstruct gd.1 gd.2.1,h gd⟩

/-- Semantic four-block assertion on arbitrary full binary inputs.
The parameter of the reduction only enters the safety automaton. -/
def Four (D : Safety α) (b : Nat) :=
  ∀ t : Full α, ∃ X : Deco, ∀ U, ∃ Z,
    (D.Accepts t ∧ RawGuard t →
      Legal (parse t) X ∧ (Game.Valid (joint (parse t) X) U →
        Game.PathWitness (joint (parse t) X) U start Z)) ∧ AtMost Z b

theorem four_iff (D : Safety α) (b : Nat) :
    Four D b ↔ ∀ t, D.Accepts t → FixedCost t b := by
  unfold Four
  rw [← Game.four_blocks (fun t : Full α => joint (parse t))
    (fun t => D.Accepts t ∧ RawGuard t) (fun t => Legal (parse t)) start b]
  constructor
  · intro test t safe
    exact (fixed_parse ..).mpr (fun gd _ => test t ⟨safe,gd⟩)
  · rintro win t ⟨safe,gd⟩
    have eq := reconstruct gd.1 gd.2.1
    have localGuard := (raw_guard (parse t) (starts t)).mp (eq ▸ gd)
    exact (fixed_parse ..).mp (win t safe) gd localGuard.guard

variable (p : List Pilot.Op) (m : Nat)

def singles (x : Nat) := TM.row p m (Unary.singles x)
def fibers (x : Nat) := TM.row p m (Unary.fibers x)

theorem recognizes_single (x : Nat) :
    Recognizes (TM.system p m) (singles p m x) (singleton x) := TM.single_domain p m x

theorem recognizes_fiber (x : Nat) :
    Recognizes (TM.system p m) (fibers p m x) (fiber x) := TM.fiber_domain p m x

def Bounded (x : Nat) := ∃ b, Four (safety (singles p m x)) b

def Compared (x : Nat) := Comparison (fibers p m x) FixedCost (Minimum (TM.system p m))

def Both (x : Nat) := Mutual (fibers p m x) FixedCost (Minimum (TM.system p m))

theorem identify_problems :
    Bounded p m = Sentence (TM.system p m) ∧ Compared p m = Domination (TM.system p m) ∧
    Both p m = Equivalence (TM.system p m) := by
  refine ⟨?_,?_,?_⟩
  · funext x
    apply propext
    exact exists_congr fun b =>
      (four_iff ..).trans ((uniform_iff _ _ _ (recognizes_single p m x) b).trans (blocks_iff ..).symm)
  · exact funext fun x => propext (external _ _ _ (recognizes_fiber p m x)).1
  · exact funext fun x => propext (external _ _ _ (recognizes_fiber p m x)).2

/-- All three properties are sets of unary parameters x. The game,
the finite input alphabet and both finite-valued costs are fixed.
The input quantifies over all full binary trees over this alphabet. -/
theorem binary_complete :
    ∃ (p : List Pilot.Op) (m : Nat),
      (∀ t, ∃ b, FixedCost t b ∧ Minimum (TM.system p m) t b) ∧
      Complete SigmaOne (Bounded p m) ∧
      Complete PiTwo (Compared p m) ∧ Complete PiTwo (Both p m) ∧
      ¬ DecidableProblem (Bounded p m) ∧
      ¬ DecidableProblem (Compared p m) ∧ ¬ DecidableProblem (Both p m) ∧
      ¬ SigmaOne (fun x => ¬ Bounded p m x) ∧
      ¬ SigmaOne (Compared p m) ∧ ¬ SigmaOne (Both p m) := by
  obtain ⟨p,m,_,_,_,claims⟩ := complete
  refine ⟨p,m,finite _,?_⟩
  obtain ⟨one,cmp,both⟩ := identify_problems p m
  rw [one,cmp,both]
  exact claims

end Cost.Machine.Shape
