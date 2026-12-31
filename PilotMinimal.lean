import PilotMachines
import Index.Minimal

/-! One machine lists all minimal index pairs up to even translation. -/
namespace Pilot.Machines
open Index Finite
variable {X : Type 1} {e : X → Store} {n : Nat} {l i j : X → Nat}
    {A : ∀ x, Table (l x)}

private theorem feasible (ta : Builds e n (fun x => table (A x)))
    (u : Builds e n i) (v : Builds e n j) :
    Tests e n (fun x => (A x).indexTest (i x) (j x)) := by
  classical
  apply Builds.congr (solve_index ta u v).decision
  intro x
  exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans
    ((A x).index_iff _ _).symm))

private theorem minimal (ta : Builds e n (fun x => table (A x)))
    (u : Builds e n i) (v : Builds e n j) :
    Tests e n (fun x => (A x).minimalTest (i x) (j x)) := by
  have zero : Tests e n (fun x => j x == 0) :=
    (v.equal (constant 0)).congr (by intro x; dsimp only; cases j x <;> rfl)
  exact (feasible ta u v).both (zero.either
    ((feasible ta u v.pred).neg.both (feasible ta u.succ.parity v.pred).neg))

def indicesCode {l} (A : Table l) := pack (A.minimalIndices.map (fun p => pair p.1 p.2))

private theorem listIndices (ta : Builds e n (fun x => table (A x))) :
    Builds e n (fun x => indicesCode (A x)) := by
  have s := Games.range (((constant 2).mul (countStates ta)).add (constant 2))
  have side (a : Nat) : Listed e n (fun x =>
      ((List.range (2*(A x).states+2)).filter ((A x).minimalTest a)).map (pair a)) := by
    apply (folds (fun x => List.range (2*(A x).states+2)) (fun _ => id) (fun _ => pack)
      (fun x w ws => if (A x).minimalTest a w then pair a w :: ws else ws) (fun _ => [])
      (by simpa using s) (constant 0) (by
        intro Y d m p h w ws i v
        have g := minimal (h ta) (constant a) i
        have t := ((constant a).pair i).succ.pair v
        apply ((Builds.mul g t).add (Builds.mul (Tests.neg g) v)).congr
        intro y
        cases eq : (A (p y)).minimalTest a (w y) <;> simp [eq,pack])).congr
    intro x
    congr 1
    dsimp only
    induction List.range (2*(A x).states+2) with
    | nil => rfl
    | cons w ws ih => cases eq : (A x).minimalTest a w <;> simp [eq,ih]
  apply (append (side 0) (side 1)).congr
  intro x
  simp [indicesCode,Table.minimalIndices,List.map_map,Function.comp_def]

private structure Source : Type 1 where
  l : Nat
  A : Table l

theorem minimalIndices :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ {l : Nat} (A : Table l),
      Outputs m program (table A) (indicesCode A) := by
  let e (x : Source) (_ : Nat) := table x.A
  have t := listIndices (A := fun x : Source => x.A) (proj (e := e) (i := 0) (by decide : 0 < 1))
  obtain ⟨m,h,p,ok⟩ := t.machine
  refine ⟨m,h,p,fun {l} A => ?_⟩
  obtain ⟨s,a,b,c,d⟩ := ok ⟨l,A⟩
  exact ⟨s,a 0 (by decide),b,c,d⟩
end Pilot.Machines

#print axioms Pilot.Machines.minimalIndices

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Machines.minimalIndices] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
