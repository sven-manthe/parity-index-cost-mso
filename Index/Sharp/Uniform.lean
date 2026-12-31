import Index.Sharp.UTrim

/-! Uniform realization of all subintervals of one pending block.
We color a cut by the prefix product and the product to its next return.
The second component is arbitrary if there is no return. These colors
are proof witnesses, not part of the controller. -/
namespace Index.Sharp.Block
variable {X : Type} {A : Alg X} {r : Nat} (B : Block A r)
variable {i j : Nat} {z : A.M × A.M}

private def mark (i : Nat) (z : A.M × A.M) : Prop :=
  0 < i ∧ B.prod 0 i = z.1 ∧
  ∀ j, i < j → j ≤ B.n → B.prod 0 j = z.1 → B.prod i j = z.2

private theorem color_exists (hi : 0 < i) : ∃ z, B.mark i z := by
  by_cases ret : ∃ j, i < j ∧ j ≤ B.n ∧ B.prod 0 j = B.prod 0 i
  · obtain ⟨j,⟨ij,_,pj⟩,first⟩ := Round.least_nat ret
    exact ⟨(B.prod 0 i,B.prod i j),hi,rfl,fun l il ln pl =>
      B.extend hi ij (first l ⟨il,ln,pl⟩) ln rfl pj pl⟩
  · exact ⟨(B.prod 0 i,A.one),hi,rfl,fun j ij jn pj => False.elim (ret ⟨j,ij,jn,pj⟩)⟩

private theorem start_mark (mi : B.mark i z) (mj : B.mark j z) (ij : i < j)
    (jn : j ≤ B.n) : B.Start z.1 z.2 i := by
  obtain ⟨l,⟨il,ln,pl⟩,first⟩ := Round.least_nat
    (p := fun l => i < l ∧ l ≤ B.n ∧ B.prod 0 l = z.1) ⟨j,ij,jn,mj.2.1⟩
  refine ⟨mi.1,mi.2.1,l,il,ln,pl,mi.2.2 l il ln pl,?_⟩
  intro u iu ul pu
  have := first u ⟨iu,by omega,pu⟩
  omega

variable {s : Nat → X} {low : Nat → Prop} {R : Real A s low} {t : Nat}

/-- All adjacent marked pairs give pieces with the same product. In
the unstable case the increase of the associated counter bounds how
many pieces are needed. -/
private theorem pieces (ij : i < j) (jn : j ≤ B.n)
    (mi : B.mark i z) (mj : B.mark j z)
    (single : ∀ a b, i ≤ a → a < b → b ≤ j → B.mark a z → B.mark b z →
      (∀ l, a < l → l < b → ¬ B.mark l z) → R.ok (B.cut a) (B.cut b) z.2 t) :
    Pieces (fun u v => R.ok u v z.2 t) (B.cut i) (B.cut j) ∧
    (A.sharp z.2 ≠ z.2 →
      R.ok (B.cut i) (B.cut j) z.2 ((B.cnt j z.1 z.2 - B.cnt i z.1 z.2) * t)) := by
  generalize eq : j - i = d
  induction d using Nat.strongRecOn generalizing i with
  | ind d ih =>
    obtain ⟨l,⟨il,lj,ml⟩,first⟩ := Round.least_nat
      (p := fun l => i < l ∧ l ≤ j ∧ B.mark l z) ⟨j,ij,Nat.le_refl _,mj⟩
    have piece := single i l (Nat.le_refl _) il lj mi ml (by
      intro a ia al ma
      have := first a ⟨ia,by omega,ma⟩
      omega)
    have si := B.start_mark mi ml il (by omega)
    have grow (ne : A.sharp z.2 ≠ z.2) := B.cnt_lt ne si il (by omega) ml.2.1
    rcases Nat.eq_or_lt_of_le lj with rfl|lt
    · refine ⟨.single (B.lt il jn) piece,fun ne => R.mono ?_ piece⟩
      have := grow ne
      simpa using Nat.mul_le_mul_right t
        (show 1 ≤ B.cnt l z.1 z.2 - B.cnt i z.1 z.2 from by omega)
    have rest := ih (j-l) (by omega) lt ml (fun a b la => single a b (by omega)) rfl
    refine ⟨.cons (B.lt il (by omega)) piece rest.1,fun ne => ?_⟩
    have both := R.join (B.le (by omega) (by omega)) (B.le (by omega) jn) piece (rest.2 ne)
    rw [B.start_idem si] at both
    apply R.mono _ both
    have := grow ne
    have := B.cnt_le (p := z.1) ne (Nat.le_of_lt lt) jn
    rw [Nat.add_comm,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem mark_length (xs : List A.M) :
    (xs.flatMap fun p => (A.one :: A.elts.elems).map (fun x => (p,x))).length =
    xs.length * (A.elts.elems.length+1) := by
  induction xs with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih]
    rw [Nat.succ_mul,Nat.add_comm]

/-- Every subinterval is uniformly realizable, even across arbitrary
gaps between repeated signals. The bound depends only on the monoid,
the greedy threshold and the incoming bound. -/
theorem uniform {k h : Nat} (hb : B.Bounded R h) (cap : B.Capped k)
    (ij : i ≤ j) (jn : j ≤ B.n) :
    R.ok (B.cut i) (B.cut j) (B.prod i j) (uniformBound A k h) := by
  unfold uniformBound
  rw [← mark_length (A := A) A.elts.elems]
  let small (u v t : Nat) := v ≤ B.n → R.ok (B.cut u) (B.cut v) (B.prod u v) t
  refine colorInduction (fun u => u ≤ B.n) B.mark small ?_ ?_ ?_ ?_ _
    (show i ≤ B.n from by omega) jn ij ?_ jn
  · intro a b t u tu ok bn
    exact R.mono tu (ok bn)
  · intro a b _ _ ab none bn
    rcases Nat.eq_or_lt_of_le ab with rfl|lt
    · rw [B.unit _ bn]
      exact R.mono (Nat.zero_le h) (R.empty _)
    have : b = a + 1 := by
      by_cases eq : b = a + 1
      · exact eq
      exact False.elim (none (a+1) (by omega) (by omega) (by omega))
    subst b
    exact hb a bn
  · intro a b c t u ab bc left right cn
    rw [← B.mul ab bc cn]
    exact R.join (B.le ab (by omega)) (B.le bc cn) (left (by omega)) (right cn)
  · intro a b c t _ _ ab ma mb single bn
    have sa := B.start_mark ma mb ab bn
    rw [ma.2.2 b ab bn mb.2.1]
    have pcs := B.pieces (R := R) (t := t) ab bn ma mb (by
      intro u v au uv vb mu mv gap
      have ok := single u v au uv vb (by omega) (by omega) mu mv
        (fun l ul lv _ => gap l ul lv) (by omega)
      rwa [mu.2.2 v uv (by omega) mv.2.1] at ok)
    by_cases st : A.sharp c.2 = c.2
    · exact R.mono (Nat.mul_le_mul_right _ (by omega))
        (R.stable (B.start_idem sa) st pcs.1)
    have := cap c.1 c.2 st
    have := B.cnt_le (p := c.1) st bn (Nat.le_refl _)
    exact R.mono (Nat.mul_le_mul_right _ (by omega)) (pcs.2 st)
  · intro a ia _ _
    obtain ⟨⟨p,x⟩,m⟩ := B.color_exists (show 0 < a from by omega)
    exact ⟨(p,x),List.mem_flatMap.mpr ⟨p,A.elts.covers _,
      List.mem_map.mpr ⟨x,List.mem_cons_of_mem _ (A.elts.covers _),rfl⟩⟩,m⟩

end Index.Sharp.Block
