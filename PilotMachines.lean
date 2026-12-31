import PilotSearch

/-! Uniform Turing machine theorems for the specifications in
Index.Statement. Only the original finite tables and target interval
are provided. The machines need not implement the direct construction. -/
namespace Pilot.Machines
open Index Finite

def indexCode {l : Nat} (A : Table l) (lo width : Nat) :=
  pair (table A) (pair lo width)

def separationCode {l : Nat} (A B : Table l) (lo width : Nat) :=
  pair (table A) (indexCode B lo width)

/-- Start at instruction zero with the input on tape zero and all other
tapes blank. Halt with the input intact and the answer on tape one. -/
def Outputs (m : Nat) (program : List Op) (z out : Nat) : Prop :=
  ∃ t : Store, t 0 = z ∧ t 1 = out ∧
    Reaches program (0,encode m (fun i => if i < 1 then z else 0))
      (program.length,encode m t) ∧
    step program (program.length,encode m t) = none

private theorem realize {X : Type 1} {c : X → Nat} {f : X → Nat}
    (b : Builds (fun x _ => c x) 1 f) :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ x, Outputs m program (c x) (f x) := by
  obtain ⟨m,h,p,ok⟩ := b.machine
  refine ⟨m,h,p,fun x => ?_⟩
  obtain ⟨t,keep,eq,run,halt⟩ := ok x
  exact ⟨t,keep 0 (by decide),eq,run,halt⟩

private theorem decideProblem {X : Type 1} {l : X → Nat} {c : X → Nat}
    {P : ∀ x, Table (l x) → Prop} (s : Solves (fun x _ => c x) 1 P) :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ x, ∃ z,
      Outputs m program (c x) z ∧ z ≤ 1 ∧ (z = 1 ↔ ∃ T, P x T) := by
  classical
  obtain ⟨m,h,p,ok⟩ := realize s.decision
  refine ⟨m,h,p,fun x => ⟨_,ok x,?_,?_⟩⟩
  · dsimp only
    cases decide (∃ T, P x T) <;> decide
  · simp

private theorem synthesize {X : Type 1} {l : X → Nat} {c : X → Nat}
    {P : ∀ x, Table (l x) → Prop} (s : Solves (fun x _ => c x) 1 P) :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ x, ∃ z,
      Outputs m program (c x) z ∧ answer (P x) z := by
  obtain ⟨f,b,g⟩ := s
  obtain ⟨m,h,p,ok⟩ := realize b
  exact ⟨m,h,p,fun x => ⟨_,ok x,g x⟩⟩

private structure IndexQuery : Type 1 where
  l : Nat
  A : Table l
  lo : Nat
  width : Nat

private theorem indexSearch :
    Solves (fun (x : IndexQuery) _ => indexCode x.A x.lo x.width) 1
      (fun x T => T.equivalentIn x.A x.lo x.width) := by
  let e (x : IndexQuery) (_ : Nat) := indexCode x.A x.lo x.width
  have z := proj (e := e) (i := 0) (by decide : 0 < 1)
  apply solve_index
  · exact z.head.congr (by intro; simp only [e,indexCode,head,select_pair])
  · exact z.tail.head.congr (by intro; simp only [e,indexCode,head,tail,select_pair])
  · exact z.tail.tail.congr (by intro; simp only [e,indexCode,tail,select_pair])

theorem index :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ {l : Nat} (A : Table l) (lo width : Nat),
      ∃ z, Outputs m program (indexCode A lo width) z ∧
        z ≤ 1 ∧ (z = 1 ↔ ∃ T : Table l, T.equivalentIn A lo width) := by
  obtain ⟨m,h,p,ok⟩ := decideProblem indexSearch
  exact ⟨m,h,p,fun {l} A lo w => ok ⟨l,A,lo,w⟩⟩

theorem reindex :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ {l : Nat} (A : Table l) (lo width : Nat),
      ∃ z, Outputs m program (indexCode A lo width) z ∧
        ((z = 0 ∧ ¬∃ T : Table l, T.equivalentIn A lo width) ∨
          ∃ T : Table l, T.equivalentIn A lo width ∧ z = table T + 1) := by
  obtain ⟨m,h,p,ok⟩ := synthesize indexSearch
  exact ⟨m,h,p,fun {l} A lo w => ok ⟨l,A,lo,w⟩⟩

private structure SeparationQuery : Type 1 where
  l : Nat
  A : Table l
  B : Table l
  lo : Nat
  width : Nat

private theorem separationSearch :
    Solves (fun (x : SeparationQuery) _ => separationCode x.A x.B x.lo x.width) 1
      (fun x T => T.separates x.A x.B x.lo x.width) := by
  let e (x : SeparationQuery) (_ : Nat) := separationCode x.A x.B x.lo x.width
  have z := proj (e := e) (i := 0) (by decide : 0 < 1)
  apply solve_separation
  · exact z.head.congr (by intro; simp only [e,separationCode,head,select_pair])
  · exact z.tail.head.congr (by intro; simp only [e,separationCode,indexCode,head,tail,select_pair])
  · exact z.tail.tail.head.congr (by intro; simp only [e,separationCode,indexCode,head,tail,select_pair])
  · exact z.tail.tail.tail.congr (by intro; simp only [e,separationCode,indexCode,tail,select_pair])

theorem separation :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ {l : Nat} (A B : Table l) (lo width : Nat),
      ∃ z, Outputs m program (separationCode A B lo width) z ∧
        z ≤ 1 ∧ (z = 1 ↔ ∃ T : Table l, T.separates A B lo width) := by
  obtain ⟨m,h,p,ok⟩ := decideProblem separationSearch
  exact ⟨m,h,p,fun {l} A B lo w => ok ⟨l,A,B,lo,w⟩⟩

theorem separate :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ {l : Nat} (A B : Table l) (lo width : Nat),
      ∃ z, Outputs m program (separationCode A B lo width) z ∧
        ((z = 0 ∧ ¬∃ T : Table l, T.separates A B lo width) ∨
          ∃ T : Table l, T.separates A B lo width ∧ z = table T + 1) := by
  obtain ⟨m,h,p,ok⟩ := synthesize separationSearch
  exact ⟨m,h,p,fun {l} A B lo w => ok ⟨l,A,B,lo,w⟩⟩

end Pilot.Machines

#print axioms Pilot.Machines.index
#print axioms Pilot.Machines.reindex
#print axioms Pilot.Machines.separation
#print axioms Pilot.Machines.separate

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Machines.index, ``Pilot.Machines.reindex, ``Pilot.Machines.separation, ``Pilot.Machines.separate] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
