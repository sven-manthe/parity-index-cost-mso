import Cost.PrefixCardinality

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {r : Nat}

/-- Give each retained branch a depth interval in which it scores H
times. Greedy choice of the earliest endpoint leaves sufficient
scores for every remaining branch. -/
theorem schedule (score : Fin r → Nat → Prop) {H start : Nat} (pos : 0 < H)
    (xs : List (Fin r)) (nd : xs.Nodup)
    (enough : ∀ i ∈ xs, ∃ n ≥ start, xs.length * H ≤ tally (score i) start n) :
    ∃ (lo hi : Fin r → Nat),
      (∀ i ∈ xs, start ≤ lo i ∧ lo i < hi i ∧ tally (score i) (lo i) (hi i) = H) ∧
      (∀ i j, i ∈ xs → j ∈ xs → i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) := by
  classical
  by_cases empty : xs = []
  · exact ⟨fun _ => start,fun _ => start,by simp [empty],by simp [empty]⟩
  have someEnd : ∃ n, start ≤ n ∧ ∃ i ∈ xs, H ≤ tally (score i) start n := by
    cases xs with
    | nil => exact (empty rfl).elim
    | cons i others =>
      have mem : i ∈ i::others := List.mem_cons_self ..
      obtain ⟨n,lo,scoreCount⟩ := enough i mem
      refine ⟨n,lo,i,mem,?_⟩
      simp only [List.length_cons,Nat.succ_mul] at scoreCount
      omega
  obtain ⟨n,⟨sn,i,mem,large⟩,first⟩ := Index.Round.least_nat someEnd
  have strict : start < n := by
    have := tally_le_length (score i) start n
    omega
  have allUse (j) (hj : j ∈ xs) : tally (score j) start n ≤ H := by
    have le : tally (score j) start (n-1) < H := by
      apply Nat.lt_of_not_ge
      intro contra
      have := first (n-1) ⟨by omega,j,hj,contra⟩
      omega
    have total := tally_add (score j) (show start ≤ n-1 by omega) (show n-1 ≤ n by omega)
    have one := tally_le_length (score j) (n-1) n
    omega
  have count : tally (score i) start n = H := Nat.le_antisymm (allUse i mem) large
  let ys := xs.erase i
  have erased : ys.length = xs.length-1 := List.length_erase_of_mem mem
  have remain (j) (hj : j ∈ ys) : ∃ k ≥ n, ys.length*H ≤ tally (score j) n k := by
    have old := List.erase_subset hj
    obtain ⟨k,sk,big⟩ := enough j old
    have hasH : H ≤ xs.length*H := by
      have l : 1 ≤ xs.length := List.length_pos_iff.mpr empty
      simpa using Nat.mul_le_mul_right H l
    have nk := first k ⟨sk,j,old,Nat.le_trans hasH big⟩
    refine ⟨k,nk,?_⟩
    rw [erased,Nat.sub_mul,Nat.one_mul]
    have := tally_add (score j) sn nk
    have := allUse j old
    omega
  obtain ⟨a,b,used,apart⟩ := schedule score pos ys (nd.erase i) remain
  let lo j := if j=i then start else a j
  let hi j := if j=i then n else b j
  refine ⟨lo,hi,?_,?_⟩
  · intro j hj
    by_cases eq : j=i
    · subst j
      simp [lo,hi,strict,count]
    · have h := used j (nd.mem_erase_iff.mpr ⟨eq,hj⟩)
      simp [lo,hi,eq]
      exact ⟨by omega,h.2⟩
  · intro j k hj hk ne
    by_cases eqj : j=i
    · subst j
      have h := used k (nd.mem_erase_iff.mpr ⟨Ne.symm ne,hk⟩)
      exact .inl (by simpa [hi,lo,Ne.symm ne] using h.1)
    · by_cases eqk : k=i
      · subst k
        have h := used j (nd.mem_erase_iff.mpr ⟨eqj,hj⟩)
        exact .inr (by simpa [hi,lo,eqj] using h.1)
      · simpa [hi,lo,eqj,eqk] using apart j k
          (nd.mem_erase_iff.mpr ⟨eqj,hj⟩) (nd.mem_erase_iff.mpr ⟨eqk,hk⟩) ne
termination_by xs.length
decreasing_by
  change ys.length < xs.length
  rw [erased]
  have := List.length_pos_iff.mpr empty
  omega

/-- At each fork one of the selected branches splits off permanently. -/
def IsFork (ray : Fin r → Word.Ray) (i : Fin r) (j : Nat) :=
  ∃ k, pref (ray i) j = pref (ray k) j ∧ ray i j ≠ ray k j

theorem forks_bound (ray : Fin r → Word.Ray) (i : Fin r) (u v : Nat) :
    tally (IsFork ray i) u v ≤ r-1 := by
  classical
  obtain ⟨f,inj,hf⟩ := tally_represent (P := IsFork ray i) (a := u) (b := v) (Nat.le_refl _)
  have ex (j) := (hf j).2.2
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice ex
  have noReuse (j k) (lt : f j < f k) : g j ≠ g k := by
    intro eq
    have prefEq := (hg k).1
    rw [← eq] at prefEq
    have p : pref (ray i) (f k) <+: pref (ray (g j)) (f k) := ⟨[],by simpa using prefEq⟩
    have left := p.getElem (i := f j) (by simpa using lt)
    exact (hg j).2 (by simpa using left)
  have separate (j k) (same : g j = g k) : j = k := by
    apply inj
    rcases Nat.lt_trichotomy (f j) (f k) with l | e | h
    · exact (noReuse j k l same).elim
    · exact e
    · exact (noReuse k j h same.symm).elim
  have count := count_image g separate (xs := (List.finRange r).erase i)
    (fun j => (List.nodup_finRange r).mem_erase_iff.mpr ⟨fun h => (hg j).2 (by rw [h]),List.mem_finRange _⟩)
  simpa [List.length_erase_of_mem (List.mem_finRange i)] using count

private theorem pieces_bound {score fork : Nat → Prop} {u v L : Nat} (_uv : u ≤ v)
    (small : ∀ a b, u ≤ a → b ≤ v → (∀ j, a ≤ j → j < b → ¬ fork j) → tally score a b ≤ L) :
    tally score u v ≤ (tally fork u v+1)*L + tally fork u v := by
  by_cases some : ∃ j, u ≤ j ∧ j < v ∧ fork j
  · obtain ⟨j,⟨lo,hi,f⟩,first⟩ := Index.Round.least_nat some
    have before := small u j (Nat.le_refl _) (by omega) (fun k uk kj fk => by
      have := first k ⟨uk,by omega,fk⟩
      omega)
    have after := pieces_bound (fork := fork) (show j+1 ≤ v by omega)
      (fun a b ha hb avoid => small a b (by omega) hb avoid)
    have firstSplit := tally_add score lo (Nat.le_of_lt hi)
    have lastSplit := tally_add score (show j ≤ j+1 by omega) (show j+1 ≤ v by omega)
    have one := tally_le_length score j (j+1)
    have grow : tally fork (j+1) v + 1 ≤ tally fork u v := by
      rw [tally_add fork lo (Nat.le_of_lt hi),
        tally_add fork (show j ≤ j+1 by omega) (show j+1 ≤ v by omega),tally_one fork j f]
      omega
    have weighted := Nat.mul_le_mul_right L
      (show tally fork (j+1) v + 1 + 1 ≤ tally fork u v + 1 by omega)
    simp only [Nat.add_mul,Nat.one_mul] at weighted after ⊢
    omega
  · have no : tally fork u v = 0 := tally_zero (fun k uk kv fk => some ⟨k,uk,kv,fk⟩)
    rw [no]
    simpa using small u v (Nat.le_refl _) (Nat.le_refl _)
      (fun k uk kv fk => some ⟨k,uk,kv,fk⟩)
termination_by v-u
decreasing_by omega

theorem avoid_forks {ray : Fin r → Word.Ray} {score : Nat → Prop}
    (i : Fin r) {u v L : Nat} (_uv : u ≤ v) (large : r*(L+1) ≤ tally score u v) :
    ∃ a b, u ≤ a ∧ b ≤ v ∧ L < tally score a b ∧
      ∀ j, a ≤ j → j < b → ¬ IsFork ray i j := by
  apply Classical.byContradiction
  intro none
  have cap := pieces_bound _uv (score := score) (fork := IsFork ray i) (L := L)
    (fun a b lo hi free => Nat.le_of_not_gt fun h => none ⟨a,b,lo,hi,h,free⟩)
  have le := forks_bound ray i u v
  have room : tally (IsFork ray i) u v + 1 ≤ r := by have := i.isLt; omega
  have weighted := Nat.mul_le_mul_right L room
  rw [Nat.mul_add,Nat.mul_one] at large
  have := i.isLt
  omega

end Cost.Prefix
