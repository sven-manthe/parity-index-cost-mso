import Cost.PrefixGeometry

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l r : Nat} {A : Aut l} {V : Type}

/-- A realization changes the private labels and states on its own
step sources and side subtrees. Both endpoint states stay fixed.
Parity is required on a branch which enters one of the new side
subtrees, equivalently one which is still inside the owned region at
or beyond the finish depth. -/
structure Patch (A : Aut l) (visible : Fin l → V) (old : InputTree l)
    (ρ : A.Assignment) (I : Interval) where
  letters : InputTree l
  state : A.Assignment
  sameVisible : ∀ u, I.Own u → visible (letters u) = visible (old u)
  legal : ∀ u, I.Own u →
    A.delta (letters u) (state u) (state (u++[false])) (state (u++[true])) = true
  start : state I.start = ρ I.start
  finish : state I.finish = ρ I.finish
  parity : ∀ δ : Word.Ray, (∃ i ≥ I.hi, I.Own (pref δ i)) →
    MaxEven (fun i => A.priority (state (pref δ i)))

theorem maxEven_agree_after {f g : Nat → Nat} (h : MaxEven f) {n : Nat}
    (eq : ∀ i ≥ n, g i = f i) : MaxEven g := by
  obtain ⟨e,even,often,k,last⟩ := h
  refine ⟨e,even,?_,max n k,fun i hi => ?_⟩
  · intro j
    obtain ⟨i,hi,hit⟩ := often (max j n)
    exact ⟨i,by omega,(eq i (by omega)).trans hit⟩
  · simpa only [eq i (by omega)] using last i (by omega)

private theorem list_bound (xs : List Nat) : ∃ b, ∀ x ∈ xs, x ≤ b := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨b,bd⟩ := ih
    refine ⟨max a b,fun x mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (bd x m) (Nat.le_max_right _ _)

/-- Simultaneous replacements in one accepting run. No compared depths
across distinct branches are required by the hypothesis. -/
theorem patch_accepting {t : InputTree l} {ρ : A.Assignment} (acc : A.Accepting t ρ)
    (visible : Fin l → V) (I : Fin r → Interval)
    (free : ForkFree I) (disj : DisjointSources I) (patch : ∀ i, Patch A visible t ρ (I i)) :
    ∃ (t' : InputTree l) (ρ' : A.Assignment), A.Accepting t' ρ' ∧
      (∀ u, visible (t' u) = visible (t u)) ∧
      (∀ i u, (I i).Own u → t' u = (patch i).letters u ∧ ρ' u = (patch i).state u) ∧
      (∀ u, (¬ ∃ i, (I i).Own u) → t' u = t u ∧ ρ' u = ρ u) := by
  classical
  let values (u : Addr) : Fin l × A.Q :=
    if h : ∃ i, (I i).Own u then
      ((patch (Classical.choose h)).letters u,(patch (Classical.choose h)).state u)
    else (t u,ρ u)
  let t' u := (values u).1
  let q' u := (values u).2
  have inside (i u) (mem : (I i).Own u) :
      t' u = (patch i).letters u ∧ q' u = (patch i).state u := by
    have existsOwner : ∃ i, (I i).Own u := ⟨i,mem⟩
    have uniq := disjoint_owned free disj (Classical.choose_spec existsOwner) mem
    simp only [t',q',values,dite_eq_left existsOwner]
    exact ⟨congrArg (fun i => (patch i).letters u) uniq,congrArg (fun i => (patch i).state u) uniq⟩
  have outside (u) (none : ¬ ∃ i, (I i).Own u) : t' u = t u ∧ q' u = ρ u := by
    simp [t',q',values,none]
  have entry (u d) (none : ¬ ∃ i, (I i).Own u) : q' (u++[d]) = ρ (u++[d]) := by
    by_cases next : ∃ i, (I i).Own (u++[d])
    · obtain ⟨i,mem⟩ := next
      have start := Interval.enter mem (fun now => none ⟨i,now⟩)
      rw [(inside i _ mem).2,← start,(patch i).start]
    · exact (outside _ next).2
  have within (i u d) (mem : (I i).Own u) :
      q' (u++[d]) = (patch i).state (u++[d]) := by
    by_cases same : (I i).Own (u++[d])
    · exact (inside i _ same).2
    · have fin := Interval.leave mem same
      have orig : (patch i).state (u++[d]) = ρ (u++[d]) := by
        rw [← fin,(patch i).finish]
      rw [orig]
      by_cases next : ∃ j, (I j).Own (u++[d])
      · obtain ⟨j,hj⟩ := next
        have start := Interval.enter hj <| fun now => same ((disjoint_owned free disj mem now).symm ▸ hj)
        rw [(inside j _ hj).2,← start,(patch j).start]
      · exact (outside _ next).2
  refine ⟨t',q',⟨⟨?_,?_⟩,?_⟩,?_,inside,outside⟩
  · have eq : q' [] = ρ [] := by
      by_cases got : ∃ i, (I i).Own []
      · obtain ⟨i,hi⟩ := got
        have start : (I i).start = [] := by
          exact hi.1.eq_of_length_le (Nat.zero_le _)
        rw [(inside i _ hi).2,← start,(patch i).start]
      · exact (outside _ got).2
    simpa only [eq] using acc.1.1
  · intro u
    by_cases got : ∃ i, (I i).Own u
    · obtain ⟨i,hi⟩ := got
      rw [(inside i _ hi).1,(inside i _ hi).2,within i u false hi,within i u true hi]
      exact (patch i).legal u hi
    · rw [(outside u got).1,(outside u got).2,entry u false got,entry u true got]
      exact acc.1.2 u
  · intro δ
    by_cases enters : ∃ i, ∃ j ≥ (I i).hi, (I i).Own (pref δ j)
    · obtain ⟨i,j,hj,mem⟩ := enters
      exact maxEven_agree_after ((patch i).parity δ ⟨j,hj,mem⟩) (n := j)
        (fun k after => congrArg A.priority (inside i _ (Interval.own_late mem hj after)).2)
    · obtain ⟨n,bound⟩ := list_bound ((List.finRange r).map (fun i => (I i).hi))
      exact maxEven_agree_after (acc.2 δ) (n := n) (fun k after =>
        congrArg A.priority (outside _ (by
          rintro ⟨i,mem⟩
          apply enters
          have le := bound _ (List.mem_map_of_mem (f := fun i => (I i).hi) (List.mem_finRange i))
          exact ⟨i,k,by omega,mem⟩)).2)
  · intro u
    by_cases got : ∃ i, (I i).Own u
    · obtain ⟨i,hi⟩ := got
      rw [(inside i _ hi).1]
      exact (patch i).sameVisible u hi
    · rw [(outside u got).1]

end Cost.Prefix
