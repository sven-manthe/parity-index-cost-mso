import Cost.PrefixTally
import Cost.PrefixScores

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

private def inChild (d : Bool) : Addr → Option Addr
  | [] => none
  | e::u => if e=d then some u else none

private def childSites (d : Bool) (xs : List Addr) := xs.filterMap (inChild d)

private theorem child_mem {d : Bool} {xs : List Addr} {u : Addr} :
    u ∈ childSites d xs ↔ d::u ∈ xs := by
  unfold childSites
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a,mem,h⟩
    cases a with
    | nil => simp [inChild] at h
    | cons e v =>
      by_cases eq : e=d
      · simp [inChild,eq] at h
        simpa [eq,h] using mem
      · simp [inChild,eq] at h
  · exact fun h => ⟨d::u,h,by simp [inChild]⟩

private theorem child_nodup (d : Bool) {xs : List Addr} (h : xs.Nodup) :
    (childSites d xs).Nodup := by
  induction xs with
  | nil => simp [childSites]
  | cons u xs ih =>
    obtain ⟨none,tail⟩ := List.nodup_cons.mp h
    have nd := ih tail
    cases u with
    | nil => simpa [childSites,inChild,List.filterMap_cons] using nd
    | cons e v =>
      by_cases eq : e=d
      · subst e
        have h : (v :: childSites d xs).Nodup :=
          List.nodup_cons.mpr ⟨fun mem => none (child_mem.mp mem),nd⟩
        simpa [childSites,inChild,List.filterMap_cons] using h
      · simpa [childSites,inChild,List.filterMap_cons,eq] using nd

private theorem site_count {xs : List Addr} (h : xs.Nodup) :
    xs.length = (if [] ∈ xs then 1 else 0) +
      (childSites false xs).length + (childSites true xs).length := by
  induction xs with
  | nil => simp [childSites]
  | cons u xs ih =>
    obtain ⟨none,tail⟩ := List.nodup_cons.mp h
    have len := ih tail
    cases u with
    | nil =>
      simp [none,childSites,List.filterMap_cons,inChild] at len ⊢
      omega
    | cons e v =>
      cases e <;> simp [childSites,inChild] at len ⊢ <;> omega

/-- Count a step in the subtree rooted at a. -/
private def LocalScore (P : Addr → Prop) (root : Addr) (δ : Word.Ray) (i : Nat) :=
  P (root ++ pref δ i) ∨ ∃ u, (root ++ sideRoot δ i) <+: u ∧ P u

private def rayCons (d : Bool) (δ : Word.Ray) : Word.Ray
  | 0 => d
  | i+1 => δ i

private theorem rayCons_pref (d : Bool) (δ : Word.Ray) (i : Nat) :
    pref (rayCons d δ) (i+1) = d :: pref δ i := by
  rw [show i+1 = 1+i by omega,Odd.pref_add]
  have eq : (fun i => rayCons d δ (1+i)) = δ := by
    funext j
    rw [Nat.add_comm]
    rfl
  rw [eq]
  rfl

private theorem local_next {P : Addr → Prop} (root : Addr) (d : Bool) (δ : Word.Ray) (i : Nat) :
    LocalScore P root (rayCons d δ) (i+1) ↔ LocalScore P (root++[d]) δ i := by
  simp [LocalScore,sideRoot,rayCons_pref,rayCons,List.append_assoc]

private theorem child_cap {P : Addr → Prop} {root : Addr} {d : Bool} {h : Nat}
    (cap : ∀ δ n, tally (LocalScore P root δ) 0 n ≤ h) :
    ∀ δ n, tally (LocalScore P (root++[d]) δ) 0 n ≤ h := by
  intro δ n
  have le := cap (rayCons d δ) (1+n)
  have tail := tally_shift (LocalScore P root (rayCons d δ)) 1 n
  have eq := tally_congr (P := fun i => LocalScore P root (rayCons d δ) (1+i))
    (Q := LocalScore P (root++[d]) δ) (a := 0) (b := n) (fun i _ _ => by
    simpa only [Nat.add_comm 1 i] using local_next (P := P) root d δ i)
  have sum := tally_add (LocalScore P root (rayCons d δ)) (by decide : 0 ≤ 1) (show 1 ≤ 1+n by omega)
  omega

private theorem child_cap_score {P : Addr → Prop} {root : Addr} {d : Bool} {h : Nat}
    (cap : ∀ δ n, tally (LocalScore P root δ) 0 n ≤ h)
    (score : ∀ δ, LocalScore P root (rayCons d δ) 0) :
    0 < h ∧ ∀ δ n, tally (LocalScore P (root++[d]) δ) 0 n ≤ h-1 := by
  have head (δ : Word.Ray) := tally_one _ _ (score δ)
  refine ⟨?_,?_⟩
  · have := cap (rayCons d (fun _ => false)) 1
    rw [head] at this
    omega
  · intro δ n
    have le := cap (rayCons d δ) (1+n)
    have tail := tally_shift (LocalScore P root (rayCons d δ)) 1 n
    have eq := tally_congr (P := fun i => LocalScore P root (rayCons d δ) (1+i))
      (Q := LocalScore P (root++[d]) δ) (a := 0) (b := n) (fun i _ _ => by
        simpa only [Nat.add_comm 1 i] using local_next (P := P) root d δ i)
    have sum := tally_add (LocalScore P root (rayCons d δ)) (by decide : 0 ≤ 1) (show 1 ≤ 1+n by omega)
    rw [head] at sum
    omega

private theorem finite_sites {P : Addr → Prop} {root : Addr} {xs : List Addr} {h depth : Nat}
    (nodup : xs.Nodup) (bound : ∀ u ∈ xs, u.length ≤ depth)
    (subset : ∀ u ∈ xs, P (root++u))
    (cap : ∀ δ n, tally (LocalScore P root δ) 0 n ≤ h) :
    xs.length+1 ≤ 2^h := by
  induction depth generalizing h root xs with
  | zero =>
    by_cases empty : xs = []
    · simpa [empty] using Nat.one_le_pow h 2 (by decide)
    · have only : ∀ u ∈ xs, u = [] := fun u mem => List.length_eq_zero_iff.mp
        (Nat.le_zero.mp (bound u mem))
      have count : xs.length ≤ ([[]] : List Addr).length :=
        nodup.length_le_of_subset (fun u mem => by simp [only u mem])
      have hit : P root := by
        cases xs with
        | nil => exact (empty rfl).elim
        | cons u us =>
          have mem : u ∈ u::us := List.mem_cons_self ..
          simpa [only u mem] using subset u mem
      have m (δ : Word.Ray) : LocalScore P root (rayCons false δ) 0 := by
        exact .inl (by simpa [pref] using hit)
      have pos := (child_cap_score cap m).1
      have pow := Nat.pow_le_pow_right (by decide : 2 > 0) (show 1 ≤ h by omega)
      simp at count pow
      omega
  | succ depth ih =>
    have childBound (d) (u) (mem : u ∈ childSites d xs) : u.length ≤ depth := by
      have := bound (d::u) (child_mem.mp mem)
      simp at this
      omega
    have childSubset (d) (u) (mem : u ∈ childSites d xs) : P ((root++[d])++u) := by
      simpa [List.append_assoc] using subset (d::u) (child_mem.mp mem)
    have len := site_count nodup
    by_cases bothScore : [] ∈ xs ∨ (childSites false xs ≠ [] ∧ childSites true xs ≠ [])
    · have incoming (d : Bool) (δ : Word.Ray) : LocalScore P root (rayCons d δ) 0 := by
        rcases bothScore with here | both
        · exact .inl (by simpa [pref] using subset [] here)
        · have nonempty : childSites (!d) xs ≠ [] := by cases d <;> simp [both]
          cases listEq : childSites (!d) xs with
          | nil => exact (nonempty listEq).elim
          | cons u us =>
            have mem : u ∈ childSites (!d) xs := by rw [listEq]; simp
            refine .inr ⟨root++((!d)::u),?_,subset _ (child_mem.mp mem)⟩
            exact ⟨u,by simp [pref,sideRoot,rayCons,List.append_assoc]⟩
      have left := child_cap_score cap (incoming false)
      have right := child_cap_score cap (incoming true)
      have l := ih (child_nodup false nodup) (childBound false) (childSubset false) left.2
      have r := ih (child_nodup true nodup) (childBound true) (childSubset true) right.2
      rw [show h = (h-1)+1 by have := left.1; omega, Nat.pow_succ]
      split at len <;> omega
    · have noRoot : [] ∉ xs := fun h => bothScore (.inl h)
      simp [noRoot] at len
      by_cases l : childSites false xs = []
      · have r := ih (child_nodup true nodup) (childBound true) (childSubset true) (child_cap cap)
        simp [l] at len
        omega
      · have r : childSites true xs = [] :=
          Classical.byContradiction fun nonempty => bothScore (.inr ⟨l,nonempty⟩)
        have left := ih (child_nodup false nodup) (childBound false) (childSubset false) (child_cap cap)
        simp [r] at len
        omega

/-- More than 2^h−1 marked nodes force more than h scoring steps
on some finite root prefix. -/
theorem many_nodes_score {l h : Nat} {t : InputTree l} {hit : Fin l → Prop}
    (large : AtLeast (2^h) (fun u => hit (t u))) :
    ∃ δ : Word.Ray, ∃ n, h < tally (Scores hit t δ) 0 n := by
  apply Classical.byContradiction
  intro cannot
  obtain ⟨u,inj,mem⟩ := large
  let xs := (List.finRange (2^h)).map u
  have nd : xs.Nodup := List.Pairwise.map u (fun i j ne eq => ne (inj i j eq)) (List.nodup_finRange _)
  have bound : ∃ d, ∀ x ∈ xs, x.length ≤ d := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,h⟩ := ih
      exact ⟨max x.length n,fun u hu => by
        rcases List.mem_cons.mp hu with rfl | m
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (h u m) (Nat.le_max_right _ _)⟩
  obtain ⟨d,depth⟩ := bound
  have subset (x) (hx : x ∈ xs) : hit (t ([]++x)) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mem i
  have cap (δ : Word.Ray) (n) : tally (LocalScore (fun u => hit (t u)) [] δ) 0 n ≤ h := by
    have b : tally (Scores hit t δ) 0 n ≤ h := Nat.le_of_not_gt fun h => cannot ⟨δ,n,h⟩
    exact Nat.le_trans (tally_mono (fun i lo hi hsite => by
      refine ⟨lo,hi,?_⟩
      rcases hsite with src | ⟨x,side,hx⟩
      · exact ⟨_,.inl rfl,src⟩
      · exact ⟨x,.inr side,hx⟩)) b
  have total := finite_sites nd depth subset cap
  simp [xs] at total
  omega

end Cost.Prefix
