import Cost.PilotSafety

/-! The three hard problems with a deterministic safety table as
the sole input. The table decoder is total and hits every table. -/
namespace Cost.Computation.Safety
open Pilot Index Machine Machine.Shape Machine.Shape.Five
open Projection (rawInput numInput raw_num safetyAut_iff)
open Projection.DomainCode (safetyCode safety_read)

variable {α : Type} [DecidableEq α] (ls : Listing α)

omit [DecidableEq α] in
theorem safety_iff (A : Shape.Safety α) (t : Trees ls) :
    accepts ls (safetyCode ls A) t ↔ A.Accepts (rawInput ls t) := by
  rw [accepts,safety_read,safetyAut_iff]

theorem uniform_iff (A : Shape.Safety α) (r : RawCost α) (b : Nat) :
    atCap ls r (safetyCode ls A) b ↔ ∀ t, A.Accepts t → r t b := by
  constructor
  · intro test t h
    have eq := raw_num ls t
    have g := test (numInput ls t) ((safety_iff ..).mpr (by rwa [eq]))
    rwa [eq] at g
  · exact fun g t h => g _ ((safety_iff ..).mp h)

theorem comparison_iff (A : Scans α) (r s : RawCost α) :
    domination ls r s (safetyCode ls (safety A)) ↔ Comparison A r s := by
  apply forall_congr'
  intro b
  apply exists_congr
  intro c
  exact uniform_iff ls _ (fun t _ => s t b → r t c) c

variable (p : List Pilot.Op) (m : Nat)

def singletonCode (x : Nat) := safetyCode (TM.alphabet p m) (safety (singles p m x))
def fiberCode (x : Nat) := safetyCode (TM.alphabet p m) (safety (fibers p m x))

open Projection.Effective in
theorem generate : Builds Projection.Effective.env 1 (fun x => singletonCode p m x.down) ∧
    Builds Projection.Effective.env 1 (fun x => fiberCode p m x.down) :=
  ⟨Projection.DomainCode.family_build p m,Projection.DomainCode.safety_build _
    (fun x => safety (fibers p m x.down)) (SafetyCode.fiberTables p m)⟩

theorem on_codes (x : Nat) :
    (bounded (TM.alphabet p m) FixedCost (singletonCode p m x) ↔ Bounded p m x) ∧
    (domination (TM.alphabet p m) FixedCost (Minimum (TM.system p m)) (fiberCode p m x) ↔
      Compared p m x) ∧
    (equivalence (TM.alphabet p m) FixedCost (Minimum (TM.system p m)) (fiberCode p m x) ↔
      Both p m x) := by
  letI := TM.letterEq p m
  have cmp := comparison_iff (TM.alphabet p m) (fibers p m x)
  exact ⟨exists_congr (fun b => (uniform_iff _ _ _ b).trans (four_iff _ b).symm),
    cmp _ _,and_congr (cmp _ _) (cmp _ _)⟩

theorem complete :
    ∃ (p : List Pilot.Op) (m : Nat) (F J : FO),
      let a := TM.alphabet p m
      let g := Minimum (TM.system p m)
      Closed F ∧ Closed J ∧ represents a F FixedCost ∧ represents a J g ∧
      (∀ t, ∃ b, FixedCost t b ∧ g t b) ∧
      Complete SigmaOne (bounded a FixedCost) ∧
      Complete PiTwo (domination a FixedCost g) ∧
      Complete PiTwo (equivalence a FixedCost g) := by
  obtain ⟨c,body⟩ := Sim.body_exists
  let m := Pilot.width c + 2
  let p := Sim.machine c
  have found (x j : Nat) : Halts (TM.system p m) x j ↔ ∃ t, Sim.found x j t = true := by
    rw [TM.halts_iff]
    exact Sim.loop_iff (m := m+2) (by unfold m; omega) (by unfold m; omega) body x j
  letI := TM.letterEq p m
  let a := TM.alphabet p m
  obtain ⟨F,J,same⟩ := External.fixed a (TM.system p m)
  have f : represents a F.close FixedCost := fun _ _ => (same ..).1
  have j : represents a J.close (Minimum (TM.system p m)) := fun _ _ => (same ..).2
  obtain ⟨d,k⟩ := comparison_pi _ f j
  obtain ⟨u,v,w⟩ := identify_problems p m
  obtain ⟨i,r,s⟩ := identify _ found
  have h (x) := on_codes p m x
  have input : Computation.Unary (fun x => x) := proj (i := 0) (by decide)
  have left (a) := Projection.DomainCode.unary_comp ((constant a).pair input) (generate p m).1
  have right (a) := Projection.DomainCode.unary_comp ((constant a).pair input) (generate p m).2
  refine ⟨p,m,F.close,J.close,External.closed F,External.closed J,f,j,Shape.finite _,
    ⟨bounded_sigma _ f,?_⟩,⟨d,?_⟩,⟨k,?_⟩⟩
  · rintro R ⟨Q,dec,g⟩
    obtain ⟨tag,hits⟩ := Sim.tag dec
    refine ⟨_,(left tag).machine,fun x => (h (pair tag x)).1.trans ?_⟩
    rw [u,i]
    exact (hits x 0).trans (g x).symm
  · rintro R ⟨Q,dec,g⟩
    obtain ⟨tag,hits⟩ := Sim.tag dec
    refine ⟨_,(right tag).machine,fun x => (h (pair tag x)).2.1.trans ?_⟩
    rw [v,r]
    exact (forall_congr' (hits x)).trans (g x).symm
  · rintro R ⟨Q,dec,g⟩
    obtain ⟨tag,hits⟩ := Sim.tag dec
    refine ⟨_,(right tag).machine,fun x => (h (pair tag x)).2.2.trans ?_⟩
    rw [w,s]
    exact (forall_congr' (hits x)).trans (g x).symm

end Cost.Computation.Safety
