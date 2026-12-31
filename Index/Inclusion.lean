import Index.Domination

/-! Ordinary inclusion is a derived operation. An S automaton with no
checks has arbitrarily high score on its accepted language. -/
namespace Index
open Factor

/-- A guidable presentation of the complement. The guide itself is
never computed by the decision algorithm. -/
structure Complement where
  build : {l : Nat} → Aut l → Aut l
  start : ∀ {l : Nat} (Y : Aut l), (build Y).Q
  initial : ∀ {l : Nat} (Y : Aut l), (build Y).initial (start Y) = true
  guides : ∀ {l : Nat} (Y : Aut l), (build Y).Guidable
  correct : ∀ {l : Nat} (Y : Aut l) (t : InputTree l), (build Y).accepts t ↔ ¬Y.accepts t

namespace Aut
variable {l : Nat} (A : Aut l)

/-- Guess a complete ordinary transition. At the root we may choose
any initial state, while later moves must match the parent's guess. -/
def free : STree l where
  Q := Option A.Q
  M := A.Q × A.Q × A.Q
  C := Fin 0
  states := ⟨none :: (List.finRange _).map some,by
    intro q; cases q <;> simp⟩
  moves := .prod (.fin _) (.prod (.fin _) (.fin _))
  counters := .fin 0
  stateEq := inferInstance
  start := none
  legal q a u _ :=
    (match q with | none => A.initial u.1 | some j => decide (j = u.1)) &&
      A.delta a u.1 u.2.1 u.2.2
  next _ _ u d := some (if d then u.2.2 else u.2.1)
  priority _ _ u _ := A.priority u.1
  action _ _ _ _ := Fin.elim0

private theorem covers_edge (a : Addr) (d : Bool) :
    ∃ δ : Word.Ray, Odd.pref δ a.length = a ∧ δ a.length = d := by
  let δ : Word.Ray := fun i => a[i]?.getD d
  refine ⟨δ,?_,by simp [δ]⟩
  apply List.ext_getElem (by simp [Odd.pref])
  intro i _ hi
  simp [Odd.pref,δ,List.getElem?_eq_getElem hi]

theorem free_iff (t : InputTree l) (k : Nat) : A.free.high t k ↔ A.accepts t := by
  constructor
  · rintro ⟨ρ,all⟩
    let x : Assignment A := fun u => (ρ u).1
    have correct (δ : Word.Ray) (n : Nat) :=
      Bool.and_eq_true_iff.mp (show
        ((match A.free.rayState t ρ δ n with
          | none => A.initial (x (Odd.pref δ n))
          | some j => decide (j = x (Odd.pref δ n))) &&
        A.delta (t (Odd.pref δ n)) (x (Odd.pref δ n))
          (ρ (Odd.pref δ n)).2.1 (ρ (Odd.pref δ n)).2.2) = true from (all δ).1 n)
    have matchChild (a : Addr) (d : Bool) :
        (if d then (ρ a).2.2 else (ρ a).2.1) = x (a++[d]) := by
      obtain ⟨δ,u,v⟩ := covers_edge a d
      have atChild := (correct δ (a.length+1)).1
      rw [STree.rayState,Odd.pref_succ,u,v] at atChild
      exact of_decide_eq_true atChild
    refine ⟨x,⟨(correct (fun _ => false) 0).1,?_⟩,fun δ => (all δ).2.1⟩
    intro a
    obtain ⟨δ,u,_⟩ := covers_edge a false
    have trans := (correct δ a.length).2
    rw [u] at trans
    rw [← matchChild a false,← matchChild a true]
    exact trans
  · rintro ⟨x,⟨init,trans⟩,par⟩
    let ρ : Addr → A.free.M := fun a => (x a,x (a++[false]),x (a++[true]))
    refine ⟨ρ,fun δ => ⟨?_,par δ,fun c => Fin.elim0 c⟩⟩
    intro i
    apply Bool.and_eq_true_iff.mpr
    refine ⟨?_,trans _⟩
    cases i with
    | zero => exact init
    | succ n =>
      rw [STree.rayState,Odd.pref_succ]
      simp only [free,ρ]
      cases δ n <;> simp
end Aut

variable {l : Nat}
def subsetTest (C : Complement) (D : Domination) (X Y : Aut l) :=
  D.test (C.build Y).free (guard X)

theorem subset_iff (C : Complement) (D : Domination) (X Y : Aut l) :
    subsetTest C D X Y = true ↔ ∀ t, X.accepts t → Y.accepts t := by
  simp only [subsetTest,guard_test,Aut.free_iff,C.correct,Classical.not_not,exists_const]
end Index
