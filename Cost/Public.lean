import Cost.Row

namespace Cost.Row
variable {α : Type} {T : Tree α} {n p d d' : Nat} {r prevAddr : Addr}
  {e prevMark : Mark} {X : Deco}

theorem Effective.unique (h : Effective T r e d) (h' : Effective T r e d') : d = d' := by
  cases y : e.yes <;> simp [Effective,y] at h h'
  · omega
  · apply Nat.le_antisymm
    · rcases h.2.1 with he | ⟨hs,hf,hd⟩
      · omega
      · have := h'.2.2 (d-2) hs hf
        omega
    · rcases h'.2.1 with he | ⟨hs,hf,hd⟩
      · omega
      · have := h.2.2 (d'-2) hs hf
        omega

theorem selected_live (guard : Guard T) (live : Live T r) (valid : Valid T r e)
    (eff : Effective T r e d) (mode : p+2 ≤ d) : ¬T.stop r e := by
  intro stop
  have := eff.unique (guard.stop r e live valid stop).2
  omega

theorem selected_no (U : Public T n) (guard : Guard T) (live : Live T r)
    (valid : Valid T r e) (notYes : e.yes = false) (eff : Effective T r e d)
    (mode : p+2 ≤ d) :
    ¬T.stop r e ∧ U.word (r ++ [e]) = Digits.clear (U.word r) (e.slot-1) ∧
    p+1 ≤ e.slot-1 := by
  refine ⟨selected_live guard live valid eff mode,?_,?_⟩
  · obtain ⟨y,h⟩ := e
    change y = false at notYes
    subst y
    exact U.no r h live (valid.2 rfl) (by rw [← U.width r live]; exact valid.1)
  · simp [Effective,notYes] at eff
    omega

theorem selected_yes (U : Public T n) (guard : Guard T) (live : Live T r)
    (valid : Valid T r e) (yes : e.yes = true) (eff : Effective T r e d)
    (mode : p+2 ≤ d) :
    ¬T.stop r e ∧ U.word (r ++ [e]) = Digits.inc (U.word r) (d-1) := by
  refine ⟨selected_live guard live valid eff mode,?_⟩
  obtain ⟨y,h⟩ := e
  change y = true at yes
  subst y
  have hn : h < n := by rw [← U.width r live]; exact valid.1
  apply U.yes r h (d-1) live hn
  simp only [Effective,↓reduceIte] at eff
  rcases eff.2.1 with one | ⟨small,uf,two⟩
  · omega
  refine ⟨by omega,?_,?_⟩
  · rw [show d-1 = d-2+1 by omega]
    exact (U.flag r live _ (by omega)).mp uf
  · rintro (_|j) le low
    · omega
    have := eff.2.2 j le ((U.flag r live j (by omega)).mpr low)
    omega

theorem no_mismatch_same (U : Public T n) (prev : X prevAddr = .test p prevMark)
    (live : Live T prevAddr) (valid : Valid T prevAddr prevMark)
    (ns : ¬T.stop prevAddr prevMark) (fit : p<n) :
    ¬Mismatch T X (prevAddr ++ [prevMark]) p := by
  rintro ⟨s,q,m,eq,sel,mis⟩
  have pairs := List.append_inj eq (by simpa using congrArg (fun l => l.length) eq)
  simp only [List.cons.injEq] at pairs
  obtain ⟨rfl,rfl,_⟩ := pairs
  rw [prev] at sel
  cases sel
  exact mis (U.matching prevAddr prevMark live valid ns p fit)

end Cost.Row
