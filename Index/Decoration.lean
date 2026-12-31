import Index.Alphabet

/-! A direct interface with an explicit finite alphabet, zero
initial label and a monomial correction. -/
namespace Index.Factor.Optimized
open Word

def polynomialCap (G : Game) (h : Nat) :=
  let n := states G.states G.colors (targetSize G)
  let d := G.colors/2
  (2 * (4*n+3)^d + 2) * (max 1 h)^(max 1 d)

theorem wins_mono {G : Game} {t : Tree G} {x : Pos G} {h k : Nat}
    (win : EveWins t x h) (le : h ≤ k) : EveWins t x k := by
  obtain ⟨σ,good,par⟩ := win
  exact ⟨σ,fun w p i path =>
    ⟨((good w p i path).1).mono le,(good w p i path).2⟩,par⟩

/-- The section-wise theorem with all start and table quantifiers
visible. The set of starts can be chosen after the table. -/
theorem simultaneous_rows (G : Game) (t : Tree G) (h : Nat) :
    let n := states G.states G.colors (targetSize G)
    let m := labels G.states G.colors (targetSize G)+1
    let b := correction n (G.colors/2) h
    ∃ rows : Addr → Row G m,
      (∀ a, rows a ∈ alphabet G m (t a)) ∧
      ∀ p, ¬EveWins t p b →
        Spoils t (fun x => rows x.1 x.2) 0 p (max 1 h) := by
  obtain ⟨init,T,legal,bad⟩ := section_spoiling G t h
  exact ⟨rowAt (dispatch init T),(legal_iff ..).mp (legal.dispatch init),
    fun p lost => (bad p lost).dispatch⟩

/-- There is one simultaneous decoration of the given tree, using an
enumerable alphabet. No restriction on the set of starts is necessary. -/
theorem decoration (G : Game) (t : Tree G) (h : Nat) :
    let m := labels G.states G.colors (targetSize G)+1
    ∃ rows : Addr → Row G m,
      (∀ a, rows a ∈ alphabet G m (t a)) ∧
      ∀ p, ¬EveWins t p (polynomialCap G h) →
        Spoils t (fun x => rows x.1 x.2) 0 p (max 1 h) := by
  obtain ⟨rows,legal,bad⟩ := simultaneous_rows G t h
  exact ⟨rows,legal,fun p lost => bad p (fun win => lost (wins_mono win (polynomial _ _ _)))⟩

end Index.Factor.Optimized
