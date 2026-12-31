import Cost.LowerPiece

namespace Cost.Row
open Index.Round

variable {S : Type} {L : S → Op → S → Prop}

theorem stable {f : Nat → Nat} {n b : Nat}
    (cap : ∀ i ≥ n, f i ≤ b) (grow : ∀ i ≥ n, f i ≤ f (i+1)) :
    ∃ m ≥ n, ∀ i ≥ m, f (i+1) = f i := by
  obtain ⟨k,⟨m,hm,eq⟩,le⟩ := greatest_nat
    (p := fun k => ∃ j ≥ n, f j = k) ⟨_,n,Nat.le_refl _,rfl⟩ (b := b)
    (by rintro _ ⟨j,hj,rfl⟩; exact cap j hj)
  have tail (i) (hi : m ≤ i) : f i = k := by
    induction hi with
    | refl => exact eq
    | @step i hi ih =>
      exact Nat.le_antisymm (le _ ⟨i+1, Nat.le.step (Nat.le_trans hm hi),rfl⟩)
        (Nat.le_trans (Nat.le_of_eq ih.symm) (grow i (Nat.le_trans hm hi)))
  exact ⟨m,hm,fun i hi => (tail _ (by omega)).trans (tail i hi).symm⟩

theorem no_chain (fair : ∀ (s : Nat → S) (o : Nat → Op),
    (∀ i, L (s i) (o i) (s (i+1))) → Eventually (fun i => o i ≠ .reset)) {mark : Nat → Prop} (often : Often mark)
    (x : Nat → S) (pieces : ∀ i, Piece L (x i) (x (i+1)) (mark i)) : False := by
  obtain ⟨len,hs⟩ := Classical.axiomOfChoice pieces
  obtain ⟨s,hd⟩ := Classical.axiomOfChoice hs
  obtain ⟨d,h⟩ := Classical.axiomOfChoice hd
  let c : Nat → Nat := Nat.rec 0 (fun i a => a + len i)
  have succ (i) : c (i+1) = c i + len i := rfl
  have grow (i) : c i < c (i+1) := by
    have := (h i).1
    rw [succ]
    omega
  have mono {i j} (le : i ≤ j) : c i ≤ c j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grow _))
  have large (i) : i ≤ c i := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (grow i)
  have cover (j) : ∃ i, c i ≤ j ∧ j < c (i+1) := by
    obtain ⟨i,hi,last⟩ := greatest_nat (p := fun i => c i ≤ j)
      ⟨0,Nat.zero_le j⟩ (b := j) (fun k hk => Nat.le_trans (large k) hk)
    exact ⟨i,hi,Nat.lt_of_not_ge (fun bad => Nat.not_succ_le_self i (last _ bad))⟩
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice cover
  let v (j) := s (k j) (j - c (k j))
  let r (j) := d (k j) (j - c (k j))
  have inPiece (i j) (lo : c i ≤ j) (hi : j < c (i+1)) : k j = i := by
    obtain ⟨a,z⟩ := hk j
    by_cases lt : k j < i
    · have := mono (show k j + 1 ≤ i from lt)
      omega
    by_cases gt : i < k j
    · have := mono (show i + 1 ≤ k j from gt)
      omega
    omega
  have atV (i j) (lo : c i ≤ j) (hi : j < c (i+1)) : v j = s i (j-c i) := by
    simp [v,inPiece i j lo hi]
  have atEnd (i j) (lo : c i ≤ j) (hi : j ≤ c (i+1)) : v j = s i (j-c i) := by
    by_cases lt : j < c (i+1)
    · exact atV _ _ lo lt
    have eq : j = c (i+1) := by omega
    subst j
    rw [atV (i+1) _ (Nat.le_refl _) (grow (i+1)),Nat.sub_self,(h (i+1)).2.1,
      succ, Nat.add_sub_cancel_left,(h i).2.2.1]
  have follows (j) : L (v j) (r j) (v (j+1)) := by
    obtain ⟨lo,hi⟩ := hk j
    rw [atEnd (k j) (j+1) (by omega) hi,
      show j+1-c (k j) = j-c (k j)+1 by omega]
    rw [succ] at hi
    exact (h (k j)).2.2.2.1 _ (by omega)
  obtain ⟨n, eventual⟩ := fair v r follows
  obtain ⟨i,ni,m⟩ := often n
  obtain ⟨j,lt,bad⟩ := (h i).2.2.2.2 m
  have large := large i
  have atD : r (c i+j) = d i j := by
    have keq := inPiece i (c i+j) (by omega) (by rw [succ]; omega)
    simp [r,keq]
  exact eventual _ (by omega) (atD.trans bad)

/-- At the recurrent No exits use the same parent for both targets.
At all other rounds it suffices to retain the actual parent of each
successor separately. -/
theorem no_fork_chain (fair : ∀ (s : Nat → S) (o : Nat → Op),
    (∀ i, L (s i) (o i) (s (i+1))) → Eventually (fun i => o i ≠ .reset)) {mark : Nat → Prop} (often : Often mark)
    (x : Nat → Bool → S) (parent : Nat → Bool → Bool)
    (common : ∀ i, mark i → ∀ u v, parent i u = parent i v)
    (pieces : ∀ i u, Piece L (x i (parent i u)) (x (i+1) u) (mark i)) : False := by
  obtain ⟨name,links⟩ := Cost.parents parent often common
  apply no_chain fair often (fun i => x i (name i))
  intro i
  have piece := pieces i (name (i+1))
  rw [links] at piece
  exact piece


end Cost.Row
