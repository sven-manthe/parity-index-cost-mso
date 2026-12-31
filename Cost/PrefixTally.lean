import Index.Recurrent

namespace Cost.Prefix

open Classical in
noncomputable def hitsBetween (P : Nat → Prop) (a b : Nat) : List Nat :=
  (List.range' a (b-a)).filter (fun i => decide (P i))

noncomputable def tally (P : Nat → Prop) (a b : Nat) :=
  (hitsBetween P a b).length

theorem mem_hits {P : Nat → Prop} {a b k : Nat} :
    k ∈ hitsBetween P a b ↔ a ≤ k ∧ k < b ∧ P k := by
  classical
  simp only [hitsBetween,List.mem_filter,decide_eq_true_eq,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨⟨j,lt,rfl⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨lo,hi,h⟩
    exact ⟨⟨k-a,by omega,by omega⟩,h⟩

theorem nodup_hits (P : Nat → Prop) (a b : Nat) : (hitsBetween P a b).Nodup := by
  classical
  exact List.Pairwise.filter _ (List.nodup_range' 1)

theorem tally_shift (P : Nat → Prop) (s n : Nat) :
    tally P s (s+n) = tally (fun j => P (s+j)) 0 n := by
  classical
  simp [tally,hitsBetween,Nat.add_sub_cancel_left,List.range'_eq_map_range,List.filter_map,
    Function.comp_def]

theorem tally_add (P : Nat → Prop) {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    tally P a c = tally P a b + tally P b c := by
  classical
  have eq := List.range'_append_1 (s := a) (m := b-a) (n := c-b)
  rw [show a+(b-a) = b by omega,show b-a+(c-b) = c-a by omega] at eq
  unfold tally hitsBetween
  rw [← eq,List.filter_append,List.length_append]

theorem tally_le_length (P : Nat → Prop) (a b : Nat) : tally P a b ≤ b-a := by
  classical
  simpa [tally,hitsBetween] using List.length_filter_le (fun i => decide (P i)) (List.range' a (b-a))

theorem tally_one (P : Nat → Prop) (i : Nat) (h : P i) : tally P i (i+1) = 1 := by
  classical
  simp [tally,hitsBetween,h,show i+1-i=1 by omega,List.range'_succ]

theorem tally_mono {P Q : Nat → Prop} {a b c d : Nat}
    (subset : ∀ i, a ≤ i → i < b → P i → c ≤ i ∧ i < d ∧ Q i) :
    tally P a b ≤ tally Q c d :=
  (nodup_hits P a b).length_le_of_subset (fun m h => by
    obtain ⟨lo,hi,Pm⟩ := mem_hits.mp h
    exact mem_hits.mpr (subset m lo hi Pm))

theorem tally_disjoint {P Q : Nat → Prop} {a b : Nat}
    (disj : ∀ i, a ≤ i → i < b → P i → ¬ Q i) :
    tally (fun i => P i ∨ Q i) a b = tally P a b + tally Q a b := by
  classical
  have split (xs : List Nat) (ok : ∀ i ∈ xs, P i → ¬ Q i) :
      (xs.filter (fun i => @decide (P i ∨ Q i) (Classical.propDecidable _))).length =
        (xs.filter (fun i => decide (P i))).length + (xs.filter (fun i => decide (Q i))).length := by
    induction xs with
    | nil => simp
    | cons h t ih =>
      have ht := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
      simp at ht
      by_cases p : P h
      · have q := ok h (List.mem_cons_self ..) p
        simp [p,q,ht]
        omega
      · by_cases q : Q h
        · simp [p,q,ht]
          omega
        · simp [p,q,ht]
  unfold tally hitsBetween
  exact split _ (fun i hi p => by
    have mem : i ∈ List.range' a (b-a) 1 := hi
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp mem
    exact disj _ (by omega) (by omega) p)

theorem tally_congr {P Q : Nat → Prop} {a b : Nat}
    (eq : ∀ i, a ≤ i → i < b → (P i ↔ Q i)) : tally P a b = tally Q a b := by
  exact Nat.le_antisymm (tally_mono (fun i lo hi h => ⟨lo,hi,(eq i lo hi).mp h⟩))
    (tally_mono (fun i lo hi h => ⟨lo,hi,(eq i lo hi).mpr h⟩))

theorem tally_pos {P : Nat → Prop} {a b : Nat} (pos : 0 < tally P a b) :
    ∃ i, a ≤ i ∧ i < b ∧ P i :=
  ⟨(hitsBetween P a b)[0]'pos,mem_hits.mp (List.getElem_mem pos)⟩

theorem tally_zero {P : Nat → Prop} {a b : Nat}
    (none : ∀ i, a ≤ i → i < b → ¬ P i) : tally P a b = 0 := by
  by_cases pos : 0 < tally P a b
  · obtain ⟨i,lo,hi,h⟩ := tally_pos pos
    exact (none i lo hi h).elim
  · omega

theorem tally_fibers {P : Nat → Prop} {a b slots limit : Nat} (tag : Nat → Nat)
    (range : ∀ i, a ≤ i → i < b → P i → tag i < slots)
    (fiber : ∀ q < slots, tally (fun i => P i ∧ tag i = q) a b ≤ limit) :
    tally P a b ≤ slots * limit := by
  induction slots generalizing P with
  | zero =>
    have none : tally P a b = 0 := by
      exact tally_zero (fun i lo hi h => Nat.not_lt_zero _ (range i lo hi h))
    simp [none]
  | succ k ih =>
    let low i := P i ∧ tag i < k
    let high i := P i ∧ tag i = k
    have eq : tally P a b = tally (fun i => low i ∨ high i) a b := by
      apply tally_congr
      intro i lo hi
      constructor
      · intro pi
        have := range i lo hi pi
        by_cases small : tag i < k
        · exact .inl ⟨pi,small⟩
        · exact .inr ⟨pi,by omega⟩
      · rintro (⟨pi,_⟩ | ⟨pi,_⟩) <;> exact pi
    rw [eq,tally_disjoint (fun i _ _ x y => Nat.ne_of_lt x.2 y.2),Nat.succ_mul]
    apply Nat.add_le_add _ (fiber k (Nat.lt_succ_self _))
    apply ih (fun i _ _ h => h.2)
    intro q hq
    exact Nat.le_trans (tally_mono (fun i lo hi h => ⟨lo,hi,h.1.1,h.2⟩)) (fiber q (by omega))

theorem tally_at {P : Nat → Prop} {a b n : Nat} (le : a ≤ b) (bound : n ≤ tally P a b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ tally P a k = n := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    have := tally_le_length P 0 0
    exact ⟨0,by omega,by omega,by omega⟩
  | succ b ih =>
    by_cases h : a ≤ b
    · by_cases old : n ≤ tally P a b
      · obtain ⟨k,s,t,eq⟩ := ih h old
        exact ⟨k,s,by omega,eq⟩
      · have grow := tally_add P h (show b ≤ b+1 from Nat.le_succ b)
        have max := tally_le_length P b (b+1)
        exact ⟨b+1,le,Nat.le_refl _,by omega⟩
    · have eq : a = b+1 := by omega
      subst a
      have max := tally_le_length P (b+1) (b+1)
      exact ⟨b+1,Nat.le_refl _,Nat.le_refl _,by omega⟩

theorem tally_represent {P : Nat → Prop} {a b n : Nat} (bound : n ≤ tally P a b) :
    ∃ f : Fin n → Nat, (∀ i j, f i = f j → i = j) ∧ ∀ j, a ≤ f j ∧ f j < b ∧ P (f j) := by
  let f (i : Fin n) := (hitsBetween P a b)[i.val]'(by have := i.isLt; exact Nat.lt_of_lt_of_le this bound)
  exact ⟨f,fun i j eq => Fin.ext (((nodup_hits P a b).getElem_inj).mp eq),
    fun j => mem_hits.mp (List.getElem_mem _)⟩

theorem count_image {α : Type} {n : Nat} (f : Fin n → α) (inj : ∀ i j, f i = f j → i = j)
    {xs : List α} (mem : ∀ i, f i ∈ xs) : n ≤ xs.length := by
  have nodup : ((List.finRange n).map f).Nodup :=
    List.Pairwise.map f (fun i j ne eq => ne (inj i j eq)) (List.nodup_finRange n)
  simpa using nodup.length_le_of_subset (l₂ := xs) (fun u hu => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact mem i)

theorem tally_from_inj {P : Nat → Prop} {a b n : Nat} (f : Fin n → Nat)
    (inj : ∀ i j, f i = f j → i = j) (mem : ∀ i, a ≤ f i ∧ f i < b ∧ P (f i)) :
    n ≤ tally P a b := count_image f inj (fun i => mem_hits.mpr (mem i))

end Cost.Prefix
