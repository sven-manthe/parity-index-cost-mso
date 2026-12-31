import PilotGraph
import PilotTabulate
import PilotTrees

/-! Regular tree membership is the negation of domination for a
deterministic counterless S machine forcing the input tree. -/
namespace Pilot.Finite
open Index Index.Factor
open Pilot.Tree.Joint (Presented finite guardedInput)

variable {l k : Nat}

def Graph.force (g : Graph l k) : STree l where
  Q := Fin k
  M := Fin 1
  C := Fin 0
  states := .fin _
  moves := .fin _
  counters := .fin _
  stateEq := inferInstance
  start := g.start
  legal q a _ _ := decide ((g.label q).val = a.val)
  next q _ _ i := g.step q i
  priority _ _ _ _ := 0
  action _ _ _ _ := Fin.elim0

private theorem forced_state (g : Graph l k) (t : InputTree l)
    (ρ : Addr → g.force.M) (δ : Word.Ray) (n : Nat) :
    g.force.rayState t ρ δ n = (Odd.pref δ n).foldl g.step g.start := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [STree.rayState,ih,Odd.pref_succ,List.foldl_append]
    rfl

theorem force_iff (g : Graph l k) (t : InputTree l) (h : Nat) :
    g.force.high t h ↔ t = g.tree := by
  constructor
  · rintro ⟨ρ,good⟩
    funext a
    let δ : Word.Ray := fun i => a[i]!
    have eq : Odd.pref δ a.length = a := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      simp [δ,hj]
    have leg := (good δ).1 a.length
    rw [forced_state,eq] at leg
    exact (Fin.ext (of_decide_eq_true leg)).symm
  · rintro rfl
    refine ⟨fun _ => (0 : Fin 1),fun δ => ⟨?_,?_,?_⟩⟩
    · intro i
      erw [forced_state]
      exact decide_eq_true rfl
    · exact ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩
    · intro c
      exact Fin.elim0 c

def accepts (A : Index.Table l) (g : Graph l k) :=
  !Limit.trees.adapt.test g.force (Index.guard A.read)

theorem accepts_iff (A : Index.Table l) (g : Graph l k) :
    accepts A g = true ↔ A.accepts g.tree := by
  simp [accepts,Bool.eq_false_iff,guard_test,force_iff]

theorem member {X : Type 1} {e : X → Store} {n} {l k : X → Nat}
    (A : ∀ x, Index.Table (l x)) (g : ∀ x, Graph (l x) (k x))
    (ta : Builds e n (fun x => table (A x)))
    (tg : Builds e n (fun x => Graph.code (g x))) (lk : Builds e n k) :
    Tests e n (fun x => accepts (A x) (g x)) := by
  have t : Presented e n (fun x => (g x).force)
      (fun _ => Fin.val) (fun _ => Fin.val) (fun _ => Fin.val) := by
    refine ⟨finite lk,finite (constant 1),finite (constant 0),?_,?_,?_⟩
    · exact tg.head.congr (by intro; simp [Graph.code,head,select_pair,Graph.force])
    · intro Y d m p z q a u i hq ha hu
      refine ⟨?_,?_,constant 0⟩
      · apply Builds.equal _ ha
        apply ((z tg).tail.head.atIndex hq).congr
        intro y
        simp only [Graph.code,tail,head,select_pair]
        exact array_read ..
      · cases i
        · apply ((z tg).tail.tail.head.atIndex hq).congr
          intro y
          simp only [Graph.code,tail,head,select_pair]
          exact array_read ..
        · apply ((z tg).tail.tail.tail.atIndex hq).congr
          intro y
          simp only [Graph.code,tail,select_pair]
          exact array_read ..
    · intro Y d m p z q a u i c _ _ _ _
      exact (constant 0).congr (by intro y; exact Fin.elim0 (c y))
  apply (guardedInput t ta).test.congr
  intro x
  simp only [accepts,TreeAlgorithm.adapt,Limit.trees,Bool.not_not]

end Pilot.Finite

#print axioms Pilot.Finite.member
#print axioms Pilot.Finite.accepts_iff

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Finite.member, ``Pilot.Finite.accepts_iff] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
