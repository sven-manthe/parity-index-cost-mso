import Index.Sharp.Rank

namespace Index.Sharp.Alg

variable {Y : Type} [DecidableEq Y]

theorem nodup_length {xs ys : List Y} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have mem : x ∈ ys := sub List.mem_cons_self
    have h := ih (ys := ys.erase x) rest (by
      intro a ha
      apply (List.mem_erase_of_ne (show a ≠ x from by rintro rfl; exact fresh ha)).mpr
      exact sub (List.mem_cons_of_mem _ ha))
    rw [List.length_erase_of_mem mem] at h
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

theorem mem_unique {x : Y} {l : List Y} : x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons a t ih =>
    rw [unique]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun z => z.elim (fun e => e.symm ▸ h) id⟩
    · simp [ih]

theorem nodup_unique (l : List Y) : (unique l).Nodup := by
  induction l with
  | nil => simp [unique]
  | cons a t ih =>
    rw [unique]
    split
    · exact ih
    · rename_i hn
      exact List.nodup_cons.mpr ⟨fun h => hn (mem_unique.mp h),ih⟩

variable {X : Type} (A : Alg X)

theorem mem_ideal {a x : A.M} : a ∈ A.ideal x ↔ ∃ z, A.mul z x = a := by
  unfold ideal
  rw [mem_unique,List.mem_map]
  exact ⟨fun ⟨z,_,e⟩ => ⟨z,e⟩,fun ⟨z,e⟩ => ⟨z,A.elts.covers z,e⟩⟩

theorem self_ideal (x : A.M) : x ∈ A.ideal x :=
  A.mem_ideal.mpr ⟨_,A.left _⟩

theorem rank_pos (x : A.M) : 0 < A.rank x :=
  List.length_pos_of_mem (A.self_ideal x)

theorem rank_le (x : A.M) : A.rank x ≤ A.elts.elems.length :=
  nodup_length (nodup_unique _) (fun {_} _ => A.elts.covers _)

theorem rank_mul_left (x y : A.M) : A.rank (A.mul x y) ≤ A.rank x := by
  have h : A.ideal (A.mul x y) ⊆ (A.ideal x).map (fun v => A.mul v y) := by
    intro a ha
    obtain ⟨z,rfl⟩ := A.mem_ideal.mp ha
    exact List.mem_map.mpr ⟨A.mul z x,A.mem_ideal.mpr ⟨z,rfl⟩,A.assoc _ _ _⟩
  simpa [rank] using! nodup_length (nodup_unique _) h

theorem sub_left (x y : A.M) : A.ideal (A.mul x y) ⊆ A.ideal y := by
  intro a ha
  obtain ⟨z,rfl⟩ := A.mem_ideal.mp ha
  exact A.mem_ideal.mpr ⟨_,A.assoc _ _ _⟩

theorem rank_mul_right (x y : A.M) : A.rank (A.mul x y) ≤ A.rank y :=
  nodup_length (nodup_unique _) (A.sub_left _ _)

theorem mult_of_rank {p x : A.M} (he : A.rank p = A.rank x) (hx : A.mul p x = p) :
    ∃ z, A.mul z p = x := by
  apply A.mem_ideal.mp
  apply Classical.byContradiction
  intro h
  have sub := A.sub_left p x
  rw [hx] at sub
  have sub' : x :: A.ideal p ⊆ A.ideal x := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hm
    · exact A.self_ideal _
    exact sub hm
  have bad := nodup_length (List.nodup_cons.mpr ⟨h,nodup_unique _⟩) sub'
  rw [List.length_cons] at bad
  unfold rank at he
  omega

theorem absorb {p x y : A.M} (he : A.rank p = A.rank x)
    (hx : A.mul p x = p) (hy : A.mul p y = p) : A.mul x y = x := by
  obtain ⟨z,h⟩ := A.mult_of_rank he hx
  rw [← h,A.assoc,hy]

theorem rank_sharp {x : A.M} (hx : A.mul x x = x) (hne : A.sharp x ≠ x) :
    A.rank (A.sharp x) < A.rank x := by
  have le := A.rank_mul_right (A.sharp x) x
  rw [A.sh_left x hx] at le
  have ne : A.rank (A.sharp x) ≠ A.rank x := by
    intro he
    exact hne ((A.sh_right x hx).symm.trans (A.absorb he (A.sh_left x hx) (A.sh_idem x hx)))
  omega

end Index.Sharp.Alg
