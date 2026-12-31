import Index.Interval

/-! The common infinite descent argument for diversions and restarts. -/
namespace Index.Round

/-- Raw x is read before the opening hit, raw z before the next such hit.
For a marked interval, inspect the candidate just before the first diversion
and the representative just after the last contact. The omitted middle need
not respect inner rounding, nor do we assume a bound on its length. -/
inductive Piece (K u k l h x z : Nat) : Bool → Prop
  | uninterrupted {y w} :
      Routes K u (k+l) (update K l 0 x) y →
      Inner K u k l y w z → Safe l h w → Piece K u k l h x z false
  | marked {y w a b t c tail} :
      Routes K u (k+l) (update K l 0 x) y →
      Inner K u k l y w a → Safe l h w →
      Ceiling K (u+h) (k+l) a b →
      Ceiling K (u+h) (k+l) t c → c < b →
      Inner K u k l t tail z → Safe l h tail → Piece K u k l h x z true

variable {K u k l h x z P Q : Nat} {mark : Bool}

theorem Piece.compare (piece : Piece K u k l h x z mark)
    (hv : u+h+(u+h) < K) (hp : Ceiling K (u+h) k (drop K l x) P)
    (hq : Ceiling K (u+h) k (drop K l z) Q) : Q ≤ P ∧ (mark = true → Q < P) := by
  cases piece with
  | uninterrupted start r hs =>
    obtain ⟨_,hg,hle⟩ := (interval hp hv start r hs).2
    exact ⟨Nat.le_trans (hq.2.2 _ hg.1 hg.2.1) hle, by simp⟩
  | marked start r hs before after lt s ht =>
    obtain ⟨_,hg,hlt⟩ := interval_strict hp hv start r hs before after lt s ht
    have hh := Nat.lt_of_le_of_lt (hq.2.2 _ hg.1 hg.2.1) hlt
    exact ⟨Nat.le_of_lt hh,fun _ => hh⟩

private theorem minimum (p : Nat → Nat) : ∃ n, ∀ i, p n ≤ p i := by
  suffices hh : ∀ a, ∀ m, p m = a → ∃ n, ∀ i, p n ≤ p i from hh _ 0 rfl
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro m hm
    by_cases ok : ∀ i, p m ≤ p i
    · exact ⟨m,ok⟩
    · simp at ok
      obtain ⟨j,hj⟩ := ok
      exact ih (p j) (by omega) j rfl

/-- For either list procedure, a tail decomposed into these intervals
has only finitely many marked intervals. -/
theorem stabilize (raw samples : Nat → Nat) (marked : Nat → Bool)
    (hv : u+h+(u+h) < K)
    (finite : ∀ i, Ceiling K (u+h) k (drop K l (raw i)) (samples i))
    (pieces : ∀ i, Piece K u k l h (raw i) (raw (i+1)) (marked i)) :
    ∃ n, ∀ i ≥ n, samples i = samples n ∧ marked i = false := by
  have cmp (i : Nat) := (pieces i).compare hv (finite i) (finite (i+1))
  obtain ⟨n,hn⟩ := minimum samples
  have eq (i : Nat) (hi : n ≤ i) : samples i = samples n := by
    induction hi with
    | refl => rfl
    | step hi ih =>
      exact Nat.le_antisymm (Nat.le_trans (cmp _).1 (Nat.le_of_eq ih)) (hn _)
  refine ⟨n,fun i hi => ⟨eq i hi,?_⟩⟩
  cases hh : marked i with
  | false => rfl
  | true =>
    have := (cmp i).2 hh
    have := hn (i+1)
    have := eq i hi
    omega
end Index.Round
