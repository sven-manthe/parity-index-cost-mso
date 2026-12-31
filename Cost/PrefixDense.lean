import Cost.PrefixSparse

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l d a : Nat} {A : Aut l} {V : Type} {t : InputTree l} {ρ : A.Assignment}
variable {visible : Fin l → V} {δ : Word.Ray} {color : Nat → Option (Fin d)}
variable {hit : Fin l → Prop} {mark : Fin d → A.Q → Nat → Prop}

private def actualEdge (acc : A.Accepting t ρ) (visible : Fin l → V) (δ : Word.Ray) (i : Nat) :
    EdgeChoice A visible t δ i (ρ (pref δ i)) (ρ (pref δ (i+1))) where
  letter := t (pref δ i)
  sameVisible := rfl
  sideLetters := t
  sideState := ρ
  sideVisible := fun _ _ => rfl
  sideLegal := fun u _ => acc.1.2 u
  sideParity := fun η _ => acc.2 η
  move := by
    rw [Odd.pref_succ]
    cases h : δ i <;> simpa [h,sideRoot] using acc.1.2 (pref δ i)

theorem actual_loop (acc : A.Accepting t ρ)
    {u v : Nat} (same : ρ (pref δ v) = ρ (pref δ u))
    (score : 0 < tally (Scores hit t δ) u v) : Loop visible t δ u v (ρ (pref δ u)) hit := by
  obtain ⟨i,lo,hi,k,hk,mark⟩ := tally_pos score
  refine ⟨⟨fun j => ρ (pref δ j),rfl,same,fun j _ _ => actualEdge acc visible δ j⟩,i,lo,hi,?_⟩
  rcases hk with rfl | side
  · exact .inl mark
  · exact .inr ⟨k,side,mark⟩

/-- A return before the last internal cut contributes precisely when
the actual run has a scoring step on it. -/
def Contributes (color : Nat → Option (Fin d)) (c : Fin d) (score : Nat → Prop)
    (last : Nat) (i : Nat) :=
  ∃ j ≤ last, Return color c i j ∧ 0 < tally score i j

private theorem fiber_bound (acc : A.Accepting t ρ) (pos : 0 < a)
    (absorb : Absorbs visible t δ color A hit)
    (dense : ∀ c q, Dense a (fun j => IsEvent color c q hit j visible t δ) (mark c q))
    {c : Fin d} {first last : Nat} (group : Group color c first last)
    (none : ∀ u v, first ≤ u → v ≤ last →
      ¬ Passing visible t δ color hit mark (fun j => ρ (pref δ j)) u v)
    (q : A.Q) :
    tally (fun j => Contributes color c (Scores hit t δ) last j ∧ ρ (pref δ j) = q)
      first last ≤ 2*a := by
  classical
  let contributes j := Contributes color c (Scores hit t δ) last j ∧ ρ (pref δ j) = q
  change tally contributes first last ≤ 2*a
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨old,oldlo,oldhi,oldgood⟩ := tally_pos (show 0 < tally contributes first last by omega)
  obtain ⟨u,⟨ul,uh,ug⟩,least⟩ := Index.Round.least_nat
    (p := fun j => first ≤ j ∧ j < last ∧ contributes j) ⟨old,oldlo,oldhi,oldgood⟩
  obtain ⟨v,⟨vl,vh,vg⟩,greatest⟩ := Index.Round.greatest_nat
    (p := fun j => first ≤ j ∧ j < last ∧ contributes j) ⟨old,oldlo,oldhi,oldgood⟩
    (b := last) (fun _ h => Nat.le_of_lt h.2.1)
  have changeRange : tally contributes first last ≤ tally contributes u (v+1) :=
    tally_mono (fun j lo hi h => ⟨least j ⟨lo,hi,h⟩,by have := greatest j ⟨lo,hi,h⟩; omega,h⟩)
  have uv : u ≤ v := least v ⟨vl,vh,vg⟩
  have split := tally_add contributes uv (show v ≤ v+1 from Nat.le_succ v)
  have one := tally_one contributes v vg
  have enough : 2*a ≤ tally contributes u v := by
    rw [one] at split
    omega
  have actual (j) (lo : u ≤ j) (hi : j < v) (cj : contributes j) :
      ∃ k, u < k ∧ k ≤ v ∧ Return color c j k ∧
        IsEvent color c q hit k visible t δ := by
    obtain ⟨⟨k,_,ret,positive⟩,state⟩ := cj
    obtain ⟨⟨n,_,rend,_⟩,same⟩ := vg
    have kv : k ≤ v := by
      by_cases good : k ≤ v
      · exact good
      · exact (ret.2.2 v hi (by omega) rend.2.1.1).elim
    have longGroup := (group.left rend.2.1.1 (by omega)).right ret.2.1.1 (by omega)
    have long : Loop visible t δ j v q hit := by
      rw [← state]
      exact actual_loop acc (same.trans state.symm)
        (Nat.lt_of_lt_of_le positive (tally_mono (fun i a b h => ⟨a,by omega,h⟩)))
    exact ⟨k,by have := ret.1; omega,kv,ret,j,ret,(absorb c j k v ret kv longGroup q).mpr long⟩
  obtain ⟨indices,inj,eligible⟩ := tally_represent enough
  obtain ⟨ends,he⟩ := Classical.axiomOfChoice (fun i =>
    actual (indices i) (eligible i).1 (eligible i).2.1 (eligible i).2.2)
  have events : 2*a ≤ tally (fun j => IsEvent color c q hit j visible t δ) (u+1) (v+1) := by
    refine tally_from_inj ends ?_ (fun i => ⟨by have := (he i).1; omega,
      by have := (he i).2.1; omega,(he i).2.2.2⟩)
    intro i j eq
    have li := (he i).2.2.1
    have lj := (he j).2.2.1
    rw [eq] at li
    exact inj i j (li.start_unique lj)
  have uvStrict : u < v := by
    have positive : 0 < tally contributes u v := by
      have := tally_le_length contributes u v
      omega
    have := tally_le_length contributes u v
    omega
  obtain ⟨next,_,ret,positive⟩ := ug.1
  have cv : color v = some c := by
    obtain ⟨j,_,ret,_⟩ := vg.1
    exact ret.2.1.1
  have kv : next ≤ v := by
    by_cases h : next ≤ v
    · exact h
    · exact (ret.2.2 v uvStrict (by omega) cv).elim
  have groupUV := (group.left cv (by omega)).right ret.2.1.1 ul
  have firstLoop : Loop visible t δ u next (ρ (pref δ u)) hit := by
    apply (absorb c u next v ret kv groupUV _).mpr
    exact actual_loop acc (vg.2.trans ug.2.symm)
      (Nat.lt_of_lt_of_le positive (tally_mono (fun i a b h => ⟨a,by omega,h⟩)))
  obtain ⟨m,n,lo,lt,hi,hm,hn⟩ := (dense c q).two (by omega) events
  apply none u v ul (by omega)
  refine ⟨c,groupUV,ug.2.trans vg.2.symm,⟨next,kv,ret,firstLoop⟩,m,n,by omega,lt,by omega,?_⟩
  simpa only [ug.2] using And.intro hm hn

private theorem middle_bound {c : Fin d} {first last B : Nat} {score : Nat → Prop}
    (ordered : first ≤ last) (group : Group color c first last)
    (bound : ∀ u v, first ≤ u → v ≤ last →
      (∀ j, u < j → j < v → color j ≠ some c) → tally score u v ≤ B) :
    tally score first last ≤ tally (Contributes color c score last) first last * B := by
  by_cases same : first = last
  · subst same
    have := tally_le_length score first first
    omega
  · obtain ⟨next,⟨lt,le,col⟩,minimal⟩ := Index.Round.least_nat
      (p := fun j => first < j ∧ j ≤ last ∧ color j = some c)
      ⟨last,by omega,Nat.le_refl _,group.2.1⟩
    have ret : Return color c first next :=
      ⟨lt,group.left col le,fun j fj jn h => by have := minimal j ⟨fj,by omega,h⟩; omega⟩
    have head : tally score first next ≤ B := bound first next (Nat.le_refl _) le ret.2.2
    have tail := middle_bound le (group.right col (Nat.le_of_lt lt))
      (fun i j lo hi h => bound i j (by omega) hi h)
    have contribution : tally score first next ≤ tally (Contributes color c score last) first next * B := by
      by_cases spending : 0 < tally score first next
      · have m := tally_mono (P := Contributes color c score last) (Q := Contributes color c score last)
          (a := first) (b := first+1) (c := first) (d := next)
          (fun i lo hi h => ⟨lo,by omega,h⟩)
        have keep : Contributes color c score last first := ⟨next,le,ret,spending⟩
        rw [tally_one _ _ keep] at m
        exact Nat.le_trans head (by simpa using Nat.mul_le_mul_right B m)
      · omega
    rw [tally_add score (Nat.le_of_lt lt) le,
      tally_add (Contributes color c score last) (Nat.le_of_lt lt) le,Nat.add_mul]
    exact Nat.add_le_add contribution tail
termination_by last-first
decreasing_by omega

private theorem dense_aux (acc : A.Accepting t ρ) (pos : 0 < a)
    (present : ∀ i > 0, ∃ c, color i = some c)
    (absorb : Absorbs visible t δ color A hit)
    (dense : ∀ c q, Dense a (fun j => IsEvent color c q hit j visible t δ) (mark c q))
    (height : Nat) {u v : Nat}
    (available : ∀ i c, u < i → i < v → color i = some c → d ≤ c.val + height)
    (none : ∀ b e, u ≤ b → e ≤ v →
      ¬ Passing visible t δ color hit mark (fun j => ρ (pref δ j)) b e) :
    tally (Scores hit t δ) u v ≤ (2+2*a*A.states)^height := by
  induction height generalizing u v with
  | zero =>
    have short : v ≤ u+1 := by
      apply Nat.le_of_not_gt
      intro lt
      obtain ⟨c,hc⟩ := present (u+1) (by omega)
      have := available (u+1) c (by omega) lt hc
      have := c.isLt
      omega
    have := tally_le_length (Scores hit t δ) u v
    simpa using (show tally (Scores hit t δ) u v ≤ 1 by omega)
  | succ k ih =>
    by_cases short : v ≤ u+1
    · have max := tally_le_length (Scores hit t δ) u v
      exact Nat.le_trans (show tally (Scores hit t δ) u v ≤ 1 by omega)
        (Nat.one_le_pow _ _ (by omega))
    · obtain ⟨cand,hcand⟩ := present (u+1) (by omega)
      obtain ⟨m,⟨c,hc,atC,uc,cv,cc⟩,minColor⟩ := Index.Round.least_nat
        (p := fun m => ∃ c : Fin d, c.val = m ∧ ∃ i, u < i ∧ i < v ∧ color i = some c)
        ⟨cand.val,cand,rfl,u+1,by omega,by omega,hcand⟩
      have minC (j e) (lo : u < j) (hi : j < v) (atE : color j = some e) : c ≤ e := by
        exact Fin.le_def.mpr (hc.symm ▸ minColor e.val ⟨e,rfl,j,lo,hi,atE⟩)
      obtain ⟨f,⟨uf,fv,cf⟩,first⟩ := Index.Round.least_nat
        (p := fun j => u < j ∧ j < v ∧ color j = some c) ⟨atC,uc,cv,cc⟩
      obtain ⟨s,⟨us,sv,cs⟩,last⟩ := Index.Round.greatest_nat
        (p := fun j => u < j ∧ j < v ∧ color j = some c) ⟨atC,uc,cv,cc⟩
        (b := v) (fun _ h => Nat.le_of_lt h.2.1)
      have fs : f ≤ s := first s ⟨us,sv,cs⟩
      have group : Group color c f s :=
        ⟨cf,cs,fun j lo hi e col => minC j e (by omega) (by omega) col⟩
      let base := 2+2*a*A.states
      let score := Scores hit t δ
      have piece (b e) (ub : u ≤ b) (ev : e ≤ v)
          (avoid : ∀ j, b < j → j < e → color j ≠ some c) :
          tally score b e ≤ base^k := by
        apply ih _ (fun start fin h z => none start fin (by omega) (by omega))
        intro j clr bj je h
        have le := minC j clr (by omega) (by omega) h
        have ne : c ≠ clr := fun eq => avoid j bj je (eq ▸ h)
        have lt : c.val < clr.val := Nat.lt_of_le_of_ne (Fin.le_def.mp le) (fun h => ne (Fin.ext h))
        have := available atC c uc cv cc
        omega
      have left := piece u f (Nat.le_refl _) (by omega) (fun j lo hi h => by
        have := first j ⟨lo,by omega,h⟩
        omega)
      have right := piece s v (by omega) (Nat.le_refl _) (fun j lo hi h => by
        have := last j ⟨by omega,hi,h⟩
        omega)
      have middle := middle_bound (score := score) fs group
        (fun i j fi js h => piece i j (by omega) (by omega) h)
      have counted : tally (Contributes color c score s) f s ≤ A.states * (2*a) := by
        apply tally_fibers (fun j => (ρ (pref δ j)).val) (fun j _ _ _ => (ρ (pref δ j)).isLt)
        intro tag ht
        let q : A.Q := ⟨tag,ht⟩
        have equiv : tally (fun j => Contributes color c score s j ∧ (ρ (pref δ j)).val = tag) f s =
            tally (fun j => Contributes color c score s j ∧ ρ (pref δ j) = q) f s :=
          tally_congr (fun _ _ _ => and_congr_right (fun _ =>
            ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩))
        rw [equiv]
        exact fiber_bound acc pos absorb dense group
          (fun b e fb es => none b e (by omega) (by omega)) q
      have middle' := Nat.le_trans middle (Nat.mul_le_mul_right (base^k) counted)
      have total := tally_add score (Nat.le_of_lt uf) (show f ≤ v by omega)
      have rest := tally_add score fs (Nat.le_of_lt sv)
      change tally score u v ≤ base^(k+1)
      rw [total,rest,Nat.pow_succ]
      change tally score u f + (tally score f s + tally score s v) ≤ base^k * (2+2*a*A.states)
      rw [Nat.mul_add]
      have middle'' : tally score f s ≤ base^k * (2*a*A.states) := by
        simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using middle'
      omega

/-- With dense marking, absence of any passing subinterval bounds the
number of actual scores by the stated exponential in the color count. -/
theorem dense_interval (acc : A.Accepting t ρ) (pos : 0 < a)
    (present : ∀ i > 0, ∃ c, color i = some c)
    (absorb : Absorbs visible t δ color A hit)
    (dense : ∀ c q, Dense a (fun j => IsEvent color c q hit j visible t δ) (mark c q))
    {u v : Nat} (none : ∀ b e, u ≤ b → e ≤ v →
      ¬ Passing visible t δ color hit mark (fun j => ρ (pref δ j)) b e) :
    tally (Scores hit t δ) u v ≤ (2+2*a*A.states)^d :=
  dense_aux acc pos present absorb dense d (fun _ _ _ _ _ => by omega) none

end Cost.Prefix
