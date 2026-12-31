import Cost.MachineLoop
import Cost.MachinePilot

/-! A fixed source for both reductions. Computability here uses the
finite deterministic Pilot programs. The reduction compiles a given
decider's finite table and the parameter y into the first unary number. -/
namespace Cost.Machine
open Pilot

abbrev Predicate := Nat → Nat → Nat → Prop

open Classical in
def Decides (Q : Predicate) :=
  Computes Sim.testEnv 3 (fun a => (decide (Q a.1 a.2.1 a.2.2)).toNat)

def Computable (f : Nat → Nat) := Computes (fun y _ => y) 1 f

def Universal {α C : Type} (M : System α C) : Prop :=
  ∀ Q, Decides Q → ∃ f, Computable f ∧ ∀ y j, Halts M (f y) j ↔ ∃ s, Q y j s

namespace Sim

theorem deterministic {m : Nat} {p : List Pilot.Op} {a b d : Nat × Bank m}
    (l : Reaches p a b) (r : Reaches p a d) (stop : step p b = none)
    (endAt : step p d = none) : b = d := by
  obtain ⟨i,u⟩ := reaches_iterate l stop
  obtain ⟨j,v⟩ := reaches_iterate r endAt
  exact (u _ (Nat.le_max_left i j)).symm.trans (v _ (Nat.le_max_right i j))

theorem accepts_predicate {Q : Predicate} (dec : Decides Q) :
    ∃ (p : List Pilot.Op) (m : Nat) (hm : 3 < m),
      ∀ y j s, Accept p m hm y j s ↔ Q y j s := by
  classical
  obtain ⟨m,hm,p,run⟩ := dec
  refine ⟨p,m,hm,fun y j s => ?_⟩
  obtain ⟨u,_,ans,path,stop⟩ := run (y,j,s)
  have init : input testEnv 3 (y,j,s) = arguments y j s := by
    funext i
    by_cases h : i < 3
    · simp [input,h,testEnv]
    · simp [input,h,arguments,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  rw [init] at path
  have result : encode m u ⟨3,hm⟩ 0 = true ↔ Q y j s := by
    simp [encode,Pilot.unary,ans]
    by_cases h : Q y j s <;> simp [h]
  constructor
  · rintro ⟨z,reach,done,flag⟩
    rw [deterministic reach path done stop] at flag
    exact result.mp flag
  · exact fun h => ⟨_,path,stop,result.mpr h⟩

theorem computable_index (p : List Pilot.Op) (m : Nat) : Computable (index p m) := by
  have y : Builds (fun x _ => x) 1 (fun x => x) := proj (i := 0) (by decide)
  exact ((constant (pair m (program p))).pair y).machine

theorem universal {m : Nat} {c : Cmd} (hm : 3 < m+2) (fit : width c ≤ m+2)
    (body : Body c) : Universal (TM.system (machine c) m) := by
  intro Q dec
  obtain ⟨p,n,hn,h⟩ := accepts_predicate dec
  refine ⟨index p n,computable_index p n,fun y j => ?_⟩
  rw [TM.halts_iff]
  change (∃ z, Reaches (machine c) (0,encode (m+2) (start (index p n y) j)) z ∧
      step (machine c) z = none) ↔ _
  rw [loop_iff hm fit body,search_iff p n hn]
  exact exists_congr fun s => h y j s

end Sim

/-- One machine, independent of the predicate, with two unary inputs,
finite control and finitely many two-way Boolean tapes. All runs take
at least one step. The reduction map is a total Pilot computation. -/
theorem source :
    ∃ (p : List Pilot.Op) (m : Nat), (∀ x j, Runs (TM.system p m) x j 1) ∧
      Universal (TM.system p m) := by
  obtain ⟨c,body⟩ := Sim.body_exists
  refine ⟨Sim.machine c,width c + 2,?_,Sim.universal (by omega) (by omega) body⟩
  intro x j s hs
  have z : s = 0 := by omega
  subst s
  rfl

end Cost.Machine
