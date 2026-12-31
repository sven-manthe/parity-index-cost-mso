import Cost.MachineFormulaCodes

/-! Hardness on constructor codes for arbitrary two-name matrices with
the specified five-set prefix. No arbitrary-code upper bound is assumed. -/
namespace Cost.Machine.Shape.Five
open Pilot

def BoundedMatrix (F : FO) :=
  ∃ b, ∀ T, ∃ X, ∀ U, ∃ P Z,
    F.eval (assign T X U P Z) (fun _ => []) ∧ AtMost (fun u => Z u = true) b

def IsCode (i : Nat) := ∃ F, Closed F ∧ F.number = i

def Holds (i : Nat) := ∃ F, Closed F ∧ F.number = i ∧ BoundedMatrix F

theorem on_codes (F : FO) (cl : Closed F) : Holds F.number ↔ BoundedMatrix F := by
  constructor
  · rintro ⟨G,_,eq,h⟩
    rwa [← (FO.injective G F).mp eq]
  · exact fun h => ⟨F,cl,rfl,h⟩

open Classical in
theorem generator :
    ∃ (Φ : Template) (C : Bool → Template) (B : Bool → FO),
      (∀ i, Closed (expand Φ C B i)) ∧ Family Φ C B = Sim.single := by
  obtain ⟨c,body⟩ := Sim.body_exists
  let m := width c + 2
  let p := Sim.machine c
  have found (x j : Nat) : Halts (TM.system p m) x j ↔ ∃ t, Sim.found x j t = true := by
    rw [TM.halts_iff]
    exact Sim.loop_iff (m := m+2) (by unfold m; omega) (by unfold m; omega) body x j
  obtain ⟨Φ,K,B,eq⟩ := compiled (TM.alphabet p m) (domain p m) (TM.system p m)
  refine ⟨Φ.close,K.compile,B.compile,fun n => ?_,?_⟩
  · unfold expand
    rw [K.iter_compile]
    exact Φ.closed _ (unary_scoped _)
  · rw [family,← (identify _ found).1,← (identify_problems p m).1]
    funext n
    apply propext
    exact exists_congr fun b => (eq n b).symm.trans (Five.exact p m n b)

/-- A reduction to valid codes, with a second correctness statement
for any problem agreeing on valid codes. -/
theorem hard :
    ∀ R, SigmaOne R → ∃ f, Computable f ∧ (∀ y, IsCode (f y)) ∧
      ∀ y, Holds (f y) ↔ R y := by
  obtain ⟨Φ,C,B,cl,eq⟩ := generator
  rintro R ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := Sim.tag dec
  have id : Builds (fun x _ => x) 1 (fun x => x) := proj (i := 0) (by decide)
  refine ⟨fun y => (expand Φ C B (pair a y)).number,
    (expand_build Φ C B ((constant a).pair id)).machine,fun y => ⟨_,cl _,rfl⟩,fun y => ?_⟩
  rw [on_codes _ (cl _)]
  change Family Φ C B (pair a y) ↔ _
  rw [eq]
  exact (test y 0).trans (h y).symm

theorem complement (P : Problem) (agree : ∀ F, Closed F → (P F.number ↔ BoundedMatrix F)) :
    ¬ SigmaOne (fun i => ¬ P i) := by
  classical
  rintro ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := Sim.tag dec
  obtain ⟨Φ,C,B,cl,eq⟩ := generator
  let code := fun i => (expand Φ C B i).number
  let r := fun i (_ : Nat) t => Sim.found (pair a (code i)) 0 t
  have computes : Decides (fun i j t => r i j t = true) := by
    have first : Builds Sim.testEnv 3 (fun x => x.1) :=
      (proj (i := 0) (by decide)).congr (by intro; rfl)
    have third : Builds Sim.testEnv 3 (fun x => x.2.2) :=
      (proj (i := 2) (by decide)).congr (by intro; rfl)
    have f := (constant a).pair (expand_build Φ C B first)
    have built := Sim.found_build f (constant 0) third
    unfold Decides
    simpa [r,code] using built.machine
  apply Sim.complement_not_sigma
  refine ⟨_,computes,fun i => ?_⟩
  have hits : P (code i) ↔ Sim.single i := by
    rw [← eq]
    exact agree _ (cl i)
  exact (not_congr hits).symm.trans ((h (code i)).trans (test (code i) 0).symm)

theorem undecidable (P : Problem) (agree : ∀ F, Closed F → (P F.number ↔ BoundedMatrix F)) :
    ¬ DecidableProblem P :=
  fun dec => complement P agree (Sim.sigma_of_decider dec).2

theorem codes :
    (∀ R, SigmaOne R → ∃ f, Computable f ∧ (∀ y, IsCode (f y)) ∧
      ∀ y, Holds (f y) ↔ R y) ∧
    ¬ DecidableProblem Holds ∧ ¬ SigmaOne (fun x => ¬ Holds x) :=
  ⟨hard,undecidable _ on_codes,complement _ on_codes⟩

end Cost.Machine.Shape.Five
