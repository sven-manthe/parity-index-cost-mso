import Cost.Cutoff

/-! Regular closure of the finite domain and limitedness (Section 12).
The bound below is for *all* finite values, not just the value at a
small witness. -/
namespace Cost.Prefix
open Index Index.Factor

variable {l : Nat}

theorem inclusion_of_generated (A B : Aut l)
    (h : ∀ t n, Generated t n → A.accepts t → B.accepts t) :
    ∀ t, A.accepts t → B.accepts t := by
  intro t ha
  apply Classical.byContradiction
  intro no
  obtain ⟨g,u,v⟩ := Pilot.Finite.small A (guidableComplement.build B) ha
    ((guidableComplement.correct B t).mpr no)
  exact (guidableComplement.correct B _).mp v
    (h g.tree _ ⟨g.start,g.step,g.label,fun _ => rfl⟩ u)

def LeastRegular (P : InputTree l → Prop) (D : Aut l) :=
  (∀ t, P t → D.accepts t) ∧ ∀ R : Aut l, (∀ t, P t → R.accepts t) →
    ∀ t, D.accepts t → R.accepts t

def Limited (L : InputTree l → Nat → Prop) :=
  ∃ b, ∀ t, (∃ k, L t k) → L t b

variable (S : STree l)
def sublevel (k : Nat) := guidableComplement.build (Fixed.capAut S.tabulate k)
def hull := Deactivate.defenseAut S.tabulate

theorem sublevel_iff (k : Nat) (t : InputTree l) :
    (sublevel S k).accepts t ↔ ¬ S.high t k :=
  (guidableComplement.correct _ t).trans
    (not_congr ((Fixed.capAut_iff S.tabulate t k).trans (S.tabulate_iff t k)))

theorem hull_generated {t : InputTree l} {n : Nat} (h : Generated t n) :
    (hull S).accepts t ↔ ∃ k, ¬ S.high t k :=
  (defense_on_generated S.tabulate h).trans
    (exists_congr fun k => not_congr (S.tabulate_iff t k))

theorem least_hull : LeastRegular (fun t => ∃ k, ¬ S.high t k) (hull S) := by
  constructor
  · rintro t ⟨k,h⟩
    exact inclusion_of_generated (sublevel S k) (hull S)
      (fun s _ gen a => (hull_generated S gen).mpr ⟨k,(sublevel_iff S k s).mp a⟩)
      t ((sublevel_iff S k t).mpr h)
  · intro R incl
    exact inclusion_of_generated _ _ (fun t _ g a => incl t ((hull_generated S g).mp a))

theorem hull_cap (b : Nat) :
    (∀ t, (∃ k, ¬ S.high t k) → ¬ S.high t b) ↔
    ∀ t, (hull S).accepts t → ¬ S.high t b :=
  ⟨fun h t a => (sublevel_iff S b t).mp ((least_hull S).2 (sublevel S b)
    (fun s hs => (sublevel_iff S b s).mpr (h s hs)) t a),
   fun h t a => h t ((least_hull S).1 t a)⟩

def limitedS := Limit.trees.adapt.test S (guard (hull S))

theorem limitedS_iff : limitedS S = true ↔ Limited (fun t k => ¬ S.high t k) :=
  (guard_test ..).trans (exists_congr fun b => (hull_cap S b).symm)

theorem limited_cutoff {k : Nat} (le : Limit.treeThreshold S (hull S) ≤ k)
    (yes : Limited (fun t b => ¬ S.high t b)) :
    ∀ t, (∃ b, ¬ S.high t b) → ¬ S.high t k := by
  apply (hull_cap S k).mpr
  rintro t a ⟨ρ,high⟩
  apply Limit.tree_bound S (hull S) ((limitedS_iff S).mpr yes) t a
  refine ⟨ρ,fun δ => ?_⟩
  obtain ⟨leg,par,cnt⟩ := high δ
  exact ⟨leg,par,fun c i h => Nat.lt_of_le_of_lt le (cnt c i h)⟩

theorem finiteCap_covers_hull :
    Limit.treeThreshold S (hull S) ≤ finiteCap S := by
  have g : (hull S).states ≤ generatorSize S := by
    unfold generatorSize Pilot.Finite.bound
    rw [Nat.mul_one]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide)))
  have mem {a b : Nat} (h : a ≤ b) : Limit.memory a ≤ Limit.memory b := by
    have r := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_left r _)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) r)) r
  simp only [Limit.treeThreshold,Limit.cutoff,Limit.joint,Index.guard,
    Listing.prod_len,Listing.fin_len,finiteCap,jointCap]
  have v := Nat.mul_le_mul_right (2^S.tabulate.counters) (Nat.mul_le_mul_left S.tabulate.states g)
  exact Nat.mul_le_mul (mem (Nat.mul_le_mul v (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul g g)))))) v

theorem limited_transfer {C D : InputTree l → Nat → Prop} (u : Uniform C D)
    (d : Uniform D C) (h : Limited C) : Limited D := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨k,hk⟩ := u b
  refine ⟨k,?_⟩
  rintro t ⟨j,hj⟩
  obtain ⟨i,hi⟩ := d j
  exact hk t (hb t ⟨i,hi t hj⟩)

def limitedB (B : BTree l) := limitedS B.convert

theorem limitedB_iff (B : BTree l) : limitedB B = true ↔ Limited B.low := by
  obtain ⟨_,_,u,d⟩ := B.polynomial
  have up : Uniform B.low (fun t k => ¬ B.convert.high t k) := fun b => ⟨_,u b⟩
  have down : Uniform (fun t k => ¬ B.convert.high t k) B.low := fun b => ⟨_,d b⟩
  exact (limitedS_iff _).trans ⟨limited_transfer down up,limited_transfer up down⟩

end Cost.Prefix
