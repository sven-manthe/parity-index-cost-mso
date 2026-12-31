import Index.Recurrent

/-! A color induction on finite linearly ordered cuts. In the application,
a color remembers the prefix product and the product of the next return.
This lookahead is used only in the proof. -/
namespace Index.Sharp

/-- At each level pay for two outer intervals and at most k+2 copies of
the bound between successive marked cuts. -/
def spanBound (k h : Nat) : Nat → Nat
  | 0 => h
  | w+1 => let t := spanBound k h w; t + (k+2)*t + t

theorem spanBound_ge (k h w : Nat) : h ≤ spanBound k h w := by
  induction w with
  | zero => exact Nat.le_refl _
  | succ w ih => rw [spanBound]; dsimp only; omega

/-- Markings need only cover the active internal cuts. For each fixed
color, a bound between successive marks of that color must give one
uniform bound between any two marks. -/
theorem colorInduction {C : Type} {k h : Nat}
    (cut : Nat → Prop) (mark : Nat → C → Prop)
    (small : Nat → Nat → Nat → Prop)
    (mono : ∀ {i j t u}, t ≤ u → small i j t → small i j u)
    (base : ∀ {i j}, cut i → cut j → i ≤ j →
      (∀ a, i < a → a < j → ¬cut a) → small i j h)
    (join : ∀ {i a j s t}, i ≤ a → a ≤ j →
      small i a s → small a j t → small i j (s+t))
    (chain : ∀ {i j c t}, cut i → cut j → i < j → mark i c → mark j c →
      (∀ a b, i ≤ a → a < b → b ≤ j → cut a → cut b → mark a c → mark b c →
        (∀ l, a < l → l < b → cut l → ¬mark l c) → small a b t) →
      small i j ((k+2)*t))
    (cs : List C) {i j : Nat} (ci : cut i) (cj : cut j) (ij : i ≤ j)
    (cover : ∀ l, i < l → l < j → cut l → ∃ c ∈ cs, mark l c) :
    small i j (spanBound k h cs.length) := by
  induction cs generalizing i j with
  | nil =>
    apply base ci cj ij
    intro l il lj cl
    obtain ⟨_,mem,_⟩ := cover l il lj cl
    simp at mem
  | cons c cs ih =>
    rw [List.length_cons, spanBound]
    let t := spanBound k h cs.length
    have piece {a b : Nat} (ia : i ≤ a) (ab : a ≤ b) (bj : b ≤ j)
        (ca : cut a) (cb : cut b) (no : ∀ l, a < l → l < b → cut l → ¬mark l c) :
        small a b t := by
      apply ih ca cb ab
      intro l al lb cl
      obtain ⟨d,mem,hit⟩ := cover l (by omega) (by omega) cl
      rcases List.mem_cons.mp mem with rfl | m
      · exact False.elim (no l al lb cl hit)
      · exact ⟨d,m,hit⟩
    by_cases occ : ∃ a, i < a ∧ a < j ∧ cut a ∧ mark a c
    · obtain ⟨a,⟨ia,aj,ca,ma⟩,first⟩ := Round.least_nat occ
      obtain ⟨b,⟨ib,bj,cb,mb⟩,last⟩ := Round.greatest_nat occ (b := j)
        (fun _ hm => Nat.le_of_lt hm.2.1)
      have ab : a ≤ b := first b ⟨ib,bj,cb,mb⟩
      have left : small i a t :=
        piece (Nat.le_refl _) (by omega) (by omega) ci ca (by
          intro l il la cl mc
          have := first l ⟨il,by omega,cl,mc⟩
          omega)
      have right : small b j t :=
        piece (by omega) (by omega) (Nat.le_refl _) cb cj (by
          intro l bl lj cl mc
          have := last l ⟨by omega,lj,cl,mc⟩
          omega)
      rcases Nat.eq_or_lt_of_le ab with rfl|lt
      · apply mono _ (join (by omega) (by omega) left right)
        change t + t ≤ t + (k+2)*t + t
        omega
      have middle : small a b ((k+2)*t) := by
        apply chain ca cb lt ma mb
        intro u v au uv vb cu cv _ _ no
        exact piece (by omega) (by omega) (by omega) cu cv no
      exact join (by omega) (by omega) (join (by omega) ab left middle) right
    · apply mono _ (piece (Nat.le_refl i) ij (Nat.le_refl j) ci cj
        (fun l il lj cl mc => occ ⟨l,il,lj,cl,mc⟩))
      change t ≤ t + (k+2)*t + t
      omega

end Index.Sharp
