import Index.Pair.Sections

namespace Index.Pair.Game
open Ranks
variable {G : Game} {E : G.Exit} {m : Bool → Nat}

theorem even_case (bd : G.bounded E m) (even : ∀ i, m i % 2 = 1)
    (calls : ∀ i Z, G.Solved (G.cut E m i Z)) : G.Solved E := by
  obtain ⟨D⟩ := Even.build calls
  apply D.covers
  apply alternate bd even (fun v => ¬ranked (G.losses E m) v)
  intro v l i
  apply Classical.byContradiction
  intro lose
  apply l
  exact (fixed (G.losses_mono E m) ▸ (show G.losses E m (ranked (G.losses E m)) v from ⟨i,lose⟩))

theorem odd_case (bd : G.bounded E m) (i : Bool) (odd : m i % 2 = 0)
    (calls : ∀ Z, G.Solved (G.cut E m i Z)) : G.Solved E := by
  let P (Z : Region G.V) := G.win (G.cut E m i Z)
  have mono : Mono P := fun _ _ h => G.win_mono E m i h
  have incl (a : Region G.V) (ha : Stage P a) : Sub a (G.win E) := by
    induction ha with
    | join F _ ih =>
      rintro x ⟨b,hb,hx⟩
      exact ih b hb x hx
    | step _ ih => exact restart m i _ ih
  obtain ⟨D⟩ := odd_defense bd i odd (ranked P) (fixed mono) (calls _)
  exact D.covers (fun v hv => incl _ ranked_stage v (Classical.byContradiction hv))

/-- The responding player has a positional defense, uniform on the
complement of the winning region for the two parity conditions.
Vertices, moves and directions need not be finite. -/
theorem solved (G : Game) (E : G.Exit) (m : Bool → Nat) (bd : G.bounded E m) :
    G.Solved E := by
  suffices ∀ n : Nat, ∀ (E : G.Exit) (m : Bool → Nat), G.bounded E m →
      m false + m true = n → G.Solved E from this _ E m bd rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro F M b sz
    by_cases small : ∃ i, M i = 0
    · obtain ⟨i,hi⟩ := small
      apply all_stops
      intro v u d leg
      exact Classical.byContradiction fun live => by have := b v u d leg live i; omega
    have pos (i) : 0 < M i := Nat.pos_of_ne_zero (fun e => small ⟨i,e⟩)
    have calls (i : Bool) (Z : Region G.V) : G.Solved (G.cut F M i Z) := by
      let smaller (j : Bool) := if j = i then M j - 1 else M j
      refine ih (smaller false + smaller true) ?_ _ smaller ?_ rfl
      · have := pos i
        cases i <;> simp only [smaller] <;> simp <;> omega
      intro v u d leg live j
      have lt := b v u d leg (fun h => live (.inl h)) j
      unfold smaller
      split
      · rename_i e
        subst j
        have miss : G.pr i v + 1 ≠ M i := fun h => live (.inr h)
        omega
      exact lt
    by_cases even : ∀ i, M i % 2 = 1
    · exact even_case b even calls
    simp only [Classical.not_forall] at even
    obtain ⟨i,hi⟩ := even
    exact odd_case b i (by omega) (calls i)

end Index.Pair.Game
