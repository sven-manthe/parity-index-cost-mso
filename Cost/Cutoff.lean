import Cost.Boundary
import PilotComparison

/-! A bounded generator for the defense language gives a single
threshold for the existence of an input of finite S cost. -/
namespace Cost.Prefix
open Index Index.Factor
open Pilot.Finite

private def allTrees (l : Nat) : Aut l where
  states := 1
  initial _ := true
  priority _ := 0
  delta _ _ _ _ := true

private theorem allTrees_accepts {l : Nat} (t : InputTree l) :
    (allTrees l).accepts t :=
  ⟨fun _ => (0 : Fin 1),⟨rfl,fun _ => rfl⟩,
    fun _ => ⟨0,rfl,fun i => ⟨i,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩⟩

def generatorSize {l : Nat} (S : STree l) :=
  bound l (Deactivate.defenseAut S.tabulate).states 1

/-- Cutoff of the joint game against a generator with the given size. -/
def jointCap (l q m c g : Nat) :=
  let v := (q*g)*2^c
  let e := v*((l*(m*(g*g)))*(2*2^c))
  Limit.memory e * v

def finiteCap {l : Nat} (S : STree l) :=
  jointCap l S.tabulate.states S.tabulate.moves S.tabulate.counters (generatorSize S)

private theorem threshold_generator {l g : Nat} (S : STree l)
    (G : Deactivate.Generator l g) :
    Limit.treeThreshold S G.aut =
      jointCap l S.tabulate.states S.tabulate.moves S.tabulate.counters g := by
  simp only [Limit.treeThreshold,Limit.cutoff,Limit.joint,Index.guard,
    Deactivate.Generator.aut,Listing.prod_len,Listing.fin_len,jointCap]

theorem someFinite_at {l : Nat} (S : STree l) {k : Nat}
    (le : finiteCap S ≤ k) :
    someFinite S = true ↔ ∃ t, ¬ S.high t k := by
  constructor
  · intro yes
    obtain ⟨t,accept⟩ := (inhabitedTree_iff _).mp yes
    obtain ⟨g,defense,_⟩ := small_le (Deactivate.defenseAut S.tabulate) (allTrees l)
      accept (allTrees_accepts t) (n := generatorSize S) (Nat.le_refl _)
    let G : Deactivate.Generator l (generatorSize S) := ⟨g.start,g.step,g.label⟩
    have d : (Deactivate.defenseAut S.tabulate).accepts G.tree := defense
    obtain ⟨j,h⟩ := (Deactivate.regular_defense S.tabulate G).mp d
    have test : Limit.trees.adapt.test S (guard G.aut) = true := by
      apply (guard_test ..).mpr
      exact ⟨j,fun t a high => h ((S.tabulate_iff G.tree j).mpr
        (by rwa [← (G.singleton t).mp a]))⟩
    have small := Limit.tree_bound S G.aut test G.tree ((G.singleton _).mpr rfl)
    rw [threshold_generator] at small
    refine ⟨G.tree,fun ⟨ρ,high⟩ => small ⟨ρ,fun δ => ?_⟩⟩
    obtain ⟨leg,par,cnt⟩ := high δ
    exact ⟨leg,par,fun c i h => Nat.lt_of_le_of_lt le (cnt c i h)⟩
  · rintro ⟨t,h⟩
    exact (someFinite_iff S).mpr ⟨t,k,h⟩

variable {l m n : Nat} {Y Z : Type}
  (ys : Listing Y) (zs : Listing Z) (left : Fin l → Y → Fin m)
  (right : Fin m → Z → Fin n) (B : Cost.BTree n)

theorem outer_witness {k : Nat} (le : finiteCap (outer ys zs left right B) ≤ k)
    (yes : decideOuter ys zs left right B = true) :
    ∃ t : InputTree l, ∀ y : Addr → Y, ∃ z : Addr → Z,
      B.low (join right (join left t y) z) ((B.infimum zs right).down k) := by
  obtain ⟨t,h⟩ := (someFinite_at _ le).mp yes
  obtain ⟨_,_,_,d⟩ := (B.infimum zs right).polynomial
  refine ⟨t,fun y => (B.infimum_iff zs right _ _).mp
    (d k _ (fun high => h ((supremum_iff ..).mpr ⟨y,high⟩)))⟩

end Cost.Prefix
