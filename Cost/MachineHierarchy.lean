import Cost.MachineUniversal

/-! Arithmetic classes in the Pilot model. A number is given in unary.
A set belongs to the first existential class or second universal class
by a total ternary 0/1 decider and the displayed quantifier prefix.
Reductions are total unary Pilot computations. -/
namespace Cost.Machine
open Pilot

abbrev Problem := Nat → Prop

def SigmaOne (P : Problem) :=
  ∃ Q, Decides Q ∧ ∀ y, P y ↔ ∃ s, Q y 0 s

def PiTwo (P : Problem) :=
  ∃ Q, Decides Q ∧ ∀ y, P y ↔ ∀ j, ∃ s, Q y j s

def Complete (Γ : Problem → Prop) (P : Problem) :=
  Γ P ∧ ∀ R, Γ R → ∃ f, Computable f ∧ ∀ y, P (f y) ↔ R y

open Classical in
def DecidableProblem (R : Problem) :=
  Computable (fun x => (decide (R x)).toNat)

namespace Sim

def single (x : Nat) := ∃ t, found x 0 t = true
def all (x : Nat) := ∀ j, ∃ t, found x j t = true

private theorem fixedTest {p : Nat → Nat → Nat → Bool}
    (b : Tests testEnv 3 (fun a => p a.1 a.2.1 a.2.2)) :
    Decides (fun x j s => p x j s = true) := by
  classical
  unfold Decides
  simpa using b.machine

private theorem first : Builds testEnv 3 (fun a => a.1) :=
  (proj (i := 0) (by decide)).congr (by intro; rfl)

private theorem second : Builds testEnv 3 (fun a => a.2.1) :=
  (proj (i := 1) (by decide)).congr (by intro; rfl)

private theorem third : Builds testEnv 3 (fun a => a.2.2) :=
  (proj (i := 2) (by decide)).congr (by intro; rfl)

theorem found_decides : Decides (fun x j s => found x j s = true) :=
  fixedTest (p := found) (found_build first second third)

theorem tag {Q : Predicate} (dec : Decides Q) :
    ∃ a, ∀ y j, (∃ t, found (pair a y) j t = true) ↔ ∃ s, Q y j s := by
  obtain ⟨p,m,hm,h⟩ := accepts_predicate dec
  exact ⟨pair m (program p),fun y j =>
    (search_iff p m hm y j).trans (exists_congr fun s => h y j s)⟩

theorem attach (a : Nat) : Computable (pair a) := by
  have y : Builds (fun x _ => x) 1 (fun x => x) := proj (i := 0) (by decide)
  exact ((constant a).pair y).machine

theorem single_complete : Complete SigmaOne single := by
  refine ⟨⟨_,found_decides,fun _ => Iff.rfl⟩,?_⟩
  rintro R ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := tag dec
  exact ⟨_,attach a,fun y => (test y 0).trans (h y).symm⟩

theorem all_complete : Complete PiTwo all := by
  refine ⟨⟨_,found_decides,fun _ => Iff.rfl⟩,?_⟩
  rintro R ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := tag dec
  exact ⟨_,attach a,fun y => (forall_congr' (test y)).trans (h y).symm⟩

/-- If the complement could be recognized, run its stage test on
the pair (y,y) and use that test's own tag for y. -/
theorem complement_not_sigma : ¬ SigmaOne (fun x => ¬ single x) := by
  rintro ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := tag dec
  let diag := fun y (_ : Nat) t => found (pair a (pair y y)) 0 t
  have d : Decides (fun y j s => diag y j s = true) :=
    fixedTest (p := diag)
      (found_build ((constant a).pair (first.pair first)) (constant 0) third)
  obtain ⟨b,own⟩ := tag d
  have same : single (pair b b) ↔ ¬ single (pair b b) :=
    (own b 0).trans ((test (pair b b) 0).trans (h (pair b b)).symm)
  exact (fun k => k (same.mpr k)) (fun e => same.mp e e)

/-- For totality the universal input is the stage of the hypothesized
recognizer. The new program succeeds exactly at its unsuccessful stages. -/
theorem all_not_sigma : ¬ SigmaOne all := by
  rintro ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := tag dec
  let diag := fun y j (_ : Nat) => !(found (pair a (pair y y)) 0 j)
  have d : Decides (fun y j s => diag y j s = true) :=
    fixedTest (p := diag)
      (found_build ((constant a).pair (first.pair first)) (constant 0) second).neg
  obtain ⟨b,own⟩ := tag d
  have eq := (test (pair b b) 0).trans (h (pair b b)).symm
  have same : all (pair b b) ↔ ¬ all (pair b b) := by
    rw [← not_congr eq]
    exact (forall_congr' (own b)).trans (by simp [diag])
  exact (fun k => k (same.mpr k)) (fun e => same.mp e e)

/-- A direct bounded simulation also handles a putative unary decider,
whose output is on tape one. The tested bit is read only after halt. -/
def observe (p : List Pilot.Op) (m x t : Nat) (b : Bool) :=
  let z := iterate (tick m (program p)) (beginCode m x 0 0) t
  let value := bit (head (priority (tail z) 1))
  decide (len (program p) ≤ head z) && (if b then value else !value)

theorem observe_decides (p : List Pilot.Op) (m : Nat) (b : Bool) :
    Decides (fun x _ t => observe p m x t b = true) := by
  let f := fun x (_ : Nat) t => observe p m x t b
  apply fixedTest (p := f)
  have init := start_build (constant m) first (constant 0) (constant 0)
  have st := iterate_build (constant m) (constant (program p)) init third
  have stop := (constant (len (program p))).le st.head
  have read := bits (st.tail.atIndex (constant 1)).head
  cases b with
  | false => exact stop.both read.neg
  | true => exact stop.both read

theorem observe_iff (p : List Pilot.Op) (m x t : Nat) (b : Bool) (hm : 1 < m) :
    observe p m x t b = true ↔
      let c := iterate (advance p) (beginAt m x 0 0) t
      step p c = none ∧ c.2 ⟨1,hm⟩ 0 = b := by
  have h := iterate_correct (begin_correct m x 0 0) p t
  simp only [observe,h.1,Bool.and_eq_true,decide_eq_true_eq,(h.2 ⟨1,hm⟩).read]
  cases b <;> simp [program,len_ok,step]

theorem sigma_of_decider {P : Problem} (dec : DecidableProblem P) :
    SigmaOne P ∧ SigmaOne (fun x => ¬ P x) := by
  classical
  obtain ⟨m,hm,p,run⟩ := dec
  have test (x : Nat) (b : Bool) : decide (P x) = b ↔ ∃ t, observe p m x t b = true := by
    obtain ⟨u,_,ans,path,stop⟩ := run x
    have init : input (fun y _ => y) 1 x = arguments x 0 0 := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp [input,arguments]
    rw [init] at path
    have result : encode m u ⟨1,hm⟩ 0 = decide (P x) := by
      simp only [encode,Pilot.unary,ans]
      by_cases h : P x <;> simp [h]
    constructor
    · intro yes
      obtain ⟨n,h⟩ := reaches_iterate path stop
      refine ⟨n,(observe_iff p m x n b hm).mpr ?_⟩
      change step p (iterate (advance p) (0,encode m (arguments x 0 0)) n) = none ∧ _
      simp only [beginAt,h _ (Nat.le_refl n)]
      exact ⟨stop,result.trans yes⟩
    · rintro ⟨t,ok⟩
      obtain ⟨done,flag⟩ := (observe_iff p m x t b hm).mp ok
      rw [beginAt,deterministic (iterate_reaches p _ t) path done stop] at flag
      exact result.symm.trans flag
  refine ⟨⟨_,observe_decides p m true,fun x => ?_⟩,
    ⟨_,observe_decides p m false,fun x => ?_⟩⟩
  · simpa using test x true
  · simpa using test x false

theorem single_undecidable : ¬ DecidableProblem single :=
  fun dec => complement_not_sigma (sigma_of_decider dec).2

theorem all_undecidable : ¬ DecidableProblem all :=
  fun dec => all_not_sigma (sigma_of_decider dec).1

end Sim
end Cost.Machine
