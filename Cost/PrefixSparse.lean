import Cost.PrefixReturns

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l d : Nat} {A : Aut l} {V : Type} {t : InputTree l} {visible : Fin l → V}
variable {δ : Word.Ray} {color : Nat → Option (Fin d)} {c : Fin d}
variable {q : A.Q} {hit : Fin l → Prop}

/-- A return starting here permits a loop which scores for this set.
The event itself is recorded at the return's end. -/
def GoodStart (color : Nat → Option (Fin d)) (c : Fin d) (q : A.Q) (hit : Fin l → Prop)
    (visible : Fin l → V) (t : InputTree l) (δ : Word.Ray) (u : Nat) :=
  ∃ v, Return color c u v ∧ Loop visible t δ u v q hit

private theorem realize_from_starts (absorb : Absorbs visible t δ color A hit)
    {u v : Nat} (uv : u < v) (group : Group color c u v)
    (good : GoodStart color c q hit visible t δ u) :
    ∃ path : PathChoice A visible t δ u v q q,
      tally (GoodStart color c q hit visible t δ) u v ≤ tally (path.scoreAt hit) u v := by
  classical
  by_cases next : ∃ w, u < w ∧ w < v ∧ GoodStart color c q hit visible t δ w
  · obtain ⟨w,⟨uw,wv,goodw⟩,first⟩ := Index.Round.least_nat next
    obtain ⟨z,ret,loop⟩ := good
    have cw : color w = some c := by
      obtain ⟨_,r,_⟩ := goodw
      exact r.2.1.1
    have zw : z ≤ w := by
      by_cases le : z ≤ w
      · exact le
      · exact (ret.2.2 w uw (by omega) cw).elim
    have head := (absorb c u z w ret zw (group.left cw (by omega)) q).mp loop
    obtain ⟨p,j,lo,hi,score⟩ := head
    obtain ⟨tail,large⟩ := realize_from_starts absorb wv (group.right cw (by omega)) goodw
    obtain ⟨all,keepLeft,keepRight,_⟩ := p.append tail (by omega) (by omega)
    have one : tally (GoodStart color c q hit visible t δ) u w = 1 := by
      rw [tally_add _ (show u ≤ u+1 by omega) (show u+1 ≤ w by omega), tally_one _ _ ⟨z,ret,loop⟩]
      have no : tally (GoodStart color c q hit visible t δ) (u+1) w = 0 := by
        apply tally_zero
        intro a ua aw ha
        have := first a ⟨by omega,by omega,ha⟩
        omega
      simp [no]
    have leftCount : 1 ≤ tally (all.scoreAt hit) u w := by
      have yes := keepLeft hit j ⟨lo,hi,score⟩
      have le := tally_mono (P := all.scoreAt hit) (Q := all.scoreAt hit)
        (a := j) (b := j+1) (c := u) (d := w) (fun i a b h => ⟨by omega,by omega,h⟩)
      simpa only [tally_one _ _ yes] using le
    have rightCount : tally (tail.scoreAt hit) w v ≤ tally (all.scoreAt hit) w v :=
      tally_mono (fun _ lo hi h => ⟨lo,hi,keepRight hit _ h⟩)
    refine ⟨all,?_⟩
    rw [tally_add _ (Nat.le_of_lt uw) (Nat.le_of_lt wv),one,
      tally_add _ (Nat.le_of_lt uw) (Nat.le_of_lt wv)]
    omega
  · obtain ⟨z,ret,loop⟩ := good
    have zv : z ≤ v := by
      by_cases le : z ≤ v
      · exact le
      · exact (ret.2.2 v uv (by omega) group.2.1).elim
    obtain ⟨path,j,lo,hi,score⟩ := (absorb c u z v ret zv group q).mp loop
    have one : tally (GoodStart color c q hit visible t δ) u v = 1 := by
      rw [tally_add _ (show u ≤ u+1 by omega) (show u+1 ≤ v by omega),
        tally_one _ _ ⟨z,ret,loop⟩]
      have no : tally (GoodStart color c q hit visible t δ) (u+1) v = 0 := by
        exact tally_zero (fun k a b g => next ⟨k,by omega,b,g⟩)
      simp [no]
    refine ⟨path,?_⟩
    rw [one]
    have le := tally_mono (P := path.scoreAt hit) (Q := path.scoreAt hit)
      (a := j) (b := j+1) (c := u) (d := v) (fun i a b h => ⟨by omega,by omega,h⟩)
    simpa only [tally_one (path.scoreAt hit) j ⟨lo,hi,score⟩] using le
termination_by v-u
decreasing_by omega

private theorem starts_cover_ends {a b u v : Nat} (group : Group color c u v)
    (ua : u ≤ a) (bv : b ≤ v) :
    tally (fun j => IsEvent color c q hit j visible t δ) (a+1) (b+1) ≤
      tally (GoodStart color c q hit visible t δ) u v := by
  obtain ⟨ends,inj,evt⟩ := tally_represent
    (P := fun j => IsEvent color c q hit j visible t δ) (a := a+1) (b := b+1) (Nat.le_refl _)
  have ex (i) := (evt i).2.2
  obtain ⟨starts,hs⟩ := Classical.axiomOfChoice ex
  refine tally_from_inj starts (fun i j eq => inj i j ?_) (fun i => ?_)
  · have ri := (hs i).1
    have rj := (hs j).1
    rw [eq] at ri
    exact ri.end_unique rj
  · have ret := (hs i).1
    have lo := (evt i).1
    have hi := (evt i).2.1
    have lower : u ≤ starts i := by
      by_cases le : u ≤ starts i
      · exact le
      · exact (ret.2.2 u (by omega) (by omega) group.1).elim
    exact ⟨lower,by have := ret.1; omega,ends i,ret,(hs i).2⟩

/-- Sparse marks force an actual replacement with a distinct scoring
step for each of the requested a events, at fixed endpoint states. -/
theorem sparse_interval {a : Nat} {I : Interval} {ρ : A.Assignment}
    {mark : Fin d → A.Q → Nat → Prop}
    (absorb : Absorbs visible t I.ray color A hit)
    (sparse : ∀ c q, Sparse a (fun j => IsEvent color c q hit j visible t I.ray) (mark c q))
    (passes : Passing visible t I.ray color hit mark (fun j => ρ (pref I.ray j)) I.lo I.hi) :
    ∃ p : Patch A visible t ρ I, ManyScores a I hit p.letters := by
  obtain ⟨c,group,stateSame,⟨next,_,ret,loop⟩,u,v,lu,uv,vh,mu,mv⟩ := passes
  have large := (sparse c _).2 u v uv mu mv
  let q := ρ (pref I.ray I.lo)
  have cover := starts_cover_ends (q := q) (hit := hit) (visible := visible) (t := t)
    (δ := I.ray) group (Nat.le_of_lt lu) vh
  obtain ⟨path,count⟩ := realize_from_starts absorb I.h group
    (show GoodStart color c q hit visible t I.ray I.lo from ⟨next,ret,loop⟩)
  obtain ⟨scores,inj,sc⟩ := tally_represent (Nat.le_trans large (Nat.le_trans cover count))
  obtain ⟨patch,realized⟩ := realize_edges visible I path.state path.start
    (path.finish.trans stateSame) path.edge
  refine ⟨patch,scores,inj,fun j => ?_⟩
  obtain ⟨lo,hi,slo,shi,h⟩ := sc j
  exact ⟨lo,hi,realized (scores j) slo shi hit h⟩

end Cost.Prefix
