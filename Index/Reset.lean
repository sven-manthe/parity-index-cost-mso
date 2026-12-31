import Index.Factor

/-! The numerical splice in the alternative greatest-odd step. -/
namespace Index.Factor

private theorem side {α : Type} {z : α} {x y l m r : List α}
    (cut : x ++ z :: y = l ++ m ++ r) (hz : z ∉ m) :
    (∃ t, x = l ++ m ++ t) ∨ (∃ t, y = t ++ m ++ r) := by
  rw [List.append_assoc] at cut
  rcases List.append_eq_append_iff.mp cut with ⟨a,hl,he⟩|⟨a,hx,he⟩
  · rcases List.cons_eq_append_iff.mp he with ⟨ha,hh⟩|⟨t,_,ht⟩
    · rcases List.append_eq_cons_iff.mp hh with ⟨hm,_⟩|⟨t,hm,_⟩
      · exact Or.inl ⟨[],by simp [hm,hl,ha]⟩
      · exact False.elim (hz (by simp [hm]))
    · exact Or.inr ⟨t,by rw [List.append_assoc,ht]⟩
  · rcases List.append_eq_append_iff.mp he with ⟨t,ha,_⟩|⟨t,hm,ht⟩
    · exact Or.inl ⟨t,by rw [hx,ha,List.append_assoc]⟩
    · rcases List.cons_eq_append_iff.mp ht with ⟨h,_⟩|⟨s,h,_⟩
      · exact Or.inl ⟨[],by simp [hx,hm,h]⟩
      · exact False.elim (hz (by simp [hm,h]))

variable {G : Game} {t : Tree G} {h : Nat} {x y : History G} {z : Step G}

theorem Safe.tail (hxy : Safe t h (x ++ y)) : Safe t h y := by
  intro p e l r blocks hp he eq
  exact hxy p e (x ++ l) r blocks hp he (by simp [eq])

/-- Once a reply exists, the greatest odd target cuts all tests. -/
theorem Safe.join_odd (hx : Safe t h x) (hy : Safe t h y)
    (top : target z = G.lo + G.width) (odd : target z % 2 = 1) :
    Safe t h (x ++ z :: y) := by
  intro p e l r blocks hp he eq good
  have no : z ∉ blocks.flatten := by
    intro hz
    obtain ⟨b,hb,hz⟩ := List.mem_flatten.mp hz
    obtain ⟨⟨a,_,ha⟩,le⟩ := (good b hb).2
    have := le z hz
    have upper : target a ≤ G.lo + G.width := Nat.add_le_add_left
      (Nat.le_of_lt_succ a.2.1.2.isLt) _
    omega
  rcases side eq no with ⟨s,es⟩|⟨s,es⟩
  · exact hx p e l s blocks hp he es good
  · exact hy p e s r blocks hp he es good

/-- Replace the first completed step of a safe continuation. Game legality
and the strategy transport have to be established separately. -/
theorem Safe.splice {old : Step G} (hx : Safe t h x) (cont : Safe t h (old :: y))
    (top : target z = G.lo + G.width) (odd : target z % 2 = 1) :
    Safe t h (x ++ z :: y) :=
  hx.join_odd (Safe.tail (x := [old]) cont) top odd
end Index.Factor
