import Cost.Routing
import Index.Stages

/-! Ranks on arbitrary graphs with no infinite path of even recurrent
maximum. Stage comparison supplies a well-order without ordinals. -/
namespace Cost.Routing
open Index Index.Round Index.Ranks

variable {V : Type} (edge : V → V → Prop) (pr : V → Nat) (c : Nat)

/-- A finite nonempty path, smaller priorities before its final hit.
The index counts the steps before the hit. -/
inductive Reach : V → Nat → V → Prop
  | hit {x y} (step : edge x y) (eq : pr y = c) : Reach x 0 y
  | more {x y z n} (step : edge x y) (le : pr y < c) (rest : Reach y n z) :
      Reach x (n+1) z

def before : Operator V := fun U x => ∀ n y, Reach edge pr c x n y → U y

theorem before_mono : Mono (before edge pr c) :=
  fun _ _ sub _ h n y e => sub _ (h n y e)

theorem all_ranked (even : c % 2 = 0)
    (reject : ∀ a : Nat → V, (∀ i, edge (a i) (a (i+1))) → ¬ MaxEven (fun i => pr (a i)))
    (x : V) : ranked (before edge pr c) x := by
  let P := before edge pr c
  have unfoldP : ranked P = P (ranked P) := fixed (before_mono edge pr c)
  let Bad := fun y => ¬ranked P y
  have restart (y) (bad : Bad y) : ∃ n z, Reach edge pr c y n z ∧ Bad z := by
    apply Classical.byContradiction
    intro stuck
    apply bad
    rw [unfoldP]
    exact fun n z e => Classical.byContradiction fun nz => stuck ⟨n,z,e,nz⟩
  let S := {v : V × Nat // ∃ z, Reach edge pr c v.1 v.2 z ∧ Bad z}
  have next (v : S) : ∃ w : S, edge v.val.1 w.val.1 ∧ pr w.val.1 ≤ c ∧
      (pr w.val.1 ≠ c → w.val.2 < v.val.2) := by
    obtain ⟨⟨v,n⟩,z,r,bad⟩ := v
    change Reach edge pr c v n z at r
    cases r with
    | hit step eq =>
      obtain ⟨m,h⟩ := restart z bad
      exact ⟨⟨(z,m),h⟩,step,Nat.le_of_eq eq,fun ne => False.elim (ne eq)⟩
    | @more _ y _ m e lt path =>
      exact ⟨⟨(y,m),z,path,bad⟩,e,Nat.le_of_lt lt,fun _ => Nat.lt_succ_self _⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,h⟩ := restart x bad
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice next
  let a : Nat → S := Nat.rec ⟨(x,n),h⟩ (fun _ v => f v)
  apply reject (fun i => (a i).val.1) (fun i => (hf (a i)).1)
  refine ⟨c,even,?_,1,?_⟩
  · intro j
    obtain ⟨m,⟨k,hk,eq⟩,min⟩ := least_nat
      (p := fun m => ∃ k ≥ j, (a k).val.2 = m) ⟨_,j,Nat.le_refl _,rfl⟩
    refine ⟨k+1,by omega,Classical.byContradiction fun ne => ?_⟩
    exact Nat.not_lt_of_ge (min _ ⟨k+1,by omega,rfl⟩) (eq ▸ (hf (a k)).2.2 ne)
  · rintro (_|i) ge
    · omega
    · exact (hf (a i)).2.1

def rankArena {α : Type} (v : α → V) : Selection.Arena α where
  state := fun _ => 0
  raw := fun _ => 0
  R := Region V
  base := ranked (before edge pr c)
  stamp := fun x => rank (before edge pr c) (v x)
  lt := Earlier (before edge pr c)
  wf := Ranks.wellFounded (before_mono edge pr c)
  trans := fun a b => ⟨a.1,b.2.1,a.2.2.1.trans b.2.2.1,
    fun rev => a.2.2.2 (b.2.2.1.trans rev)⟩
  total := fun _ _ => rank_stage.ordered rank_stage (before_mono edge pr c)
  same := fun _ => rfl
  parent := fun _ => none
  K := 0
  d := 0
  h := 0

theorem rank_step {α : Type} (v : α → V)
    (reject : ∀ a : Nat → V, (∀ i, edge (a i) (a (i+1))) → ¬ MaxEven (fun i => pr (a i)))
    (even : c % 2 = 0) {x y : α} (e : edge (v x) (v y)) (le : pr (v y) ≤ c) :
    let B := rankArena edge pr c v
    B.below (B.stamp y) (B.stamp x) ∧ (pr (v y) = c → B.lt (B.stamp y) (B.stamp x)) := by
  have mono := before_mono edge pr c
  have mem := enters mono (all_ranked edge pr c even reject (v x))
  rcases Nat.eq_or_lt_of_le le with eq|lt
  · have less := (before_section mono rank_stage (mem 0 _ (.hit e eq))).2
    exact ⟨.inr less,fun _ => less⟩
  · have sub : before edge pr c (rank (before edge pr c) (v x)) (v y) :=
      fun n z r => mem _ _ (.more e lt r)
    exact ⟨(in_section mono rank_stage sub).2,fun eq => False.elim (Nat.ne_of_lt lt eq)⟩

end Cost.Routing
