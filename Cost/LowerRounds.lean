import Cost.LowerChain
import Cost.Row

namespace Cost.Row
open Cost.Digits Index.Round

variable {α : Type} {T : Tree α} {X : Deco} {n b : Nat} {P : Plan T X b}

structure Rounds (n : Nat) (P : Plan T X b) where
  state : Nat → Nat → Bool → P.S
  h : Nat → Nat
  kind : Nat → Kind
  record : Nat → Word
  fit : ∀ i, h i + 1 < n
  bounded : ∀ i j, j < n → record i j < n
  charges : ∀ i, Round
    (Histories.charges (state i) P.charge) (Histories.charges (state (i+1)) P.charge) (h i) (kind i)
  /-- Main marks have effective index at least the mode. -/
  progress : ∀ i j, h i = j → kind i = .main → record i (j+1) ≤ record (i+1) (j+1)
  /-- Matching columns on consecutive equal main modes and no increase
  at the mode exclude both reasons for an exceptional last digit. -/
  ordinary : ∀ i j, h i = j → kind i = .main → h (i+1) = j → kind (i+1) = .main →
    record (i+2) (j+1) = record (i+1) (j+1) →
    Piece P.link (state (i+1) (j+1) true) (state (i+2) (j+1) true) True
  /-- At No the two targets extend the very same resetting history. -/
  ancestry : ∀ i j, j+1 < n → (j < h i ∨ (h i = j ∧ kind i = .no)) →
    ∃ parent : Bool → Bool,
      ((h i = j ∧ kind i = .no) → ∀ u v, parent u = parent v) ∧
      ∀ u, Piece P.link (state i (j+1) (parent u)) (state (i+1) (j+1) u)
        (h i = j ∧ kind i = .no)

theorem no_rounds (small : b < n) (R : Rounds n P) : False := by
  let x (i) : Charges := ⟨fun j => P.charge (R.state i j false),
    fun j => P.charge (R.state i j true)⟩
  have cap (i j) (_ : j < n) : (x i).a j < n := by
    exact Nat.lt_of_le_of_lt (P.cap _) small
  obtain ⟨j,room,tail⟩ := Digits.tails R.fit cap R.charges
  rcases tail with ⟨m,main⟩ | ⟨⟨m,side⟩,often⟩
  · obtain ⟨a,ma,flat⟩ := stable (f := fun i => R.record i (j+1)) (n := m) (b := n)
      (fun i _ => Nat.le_of_lt (R.bounded i _ room))
      (fun i hi => R.progress i j (main i hi).1 (main i hi).2)
    apply no_chain P.fair (mark := fun _ => True) (fun i => ⟨i,Nat.le_refl _,trivial⟩)
      (fun i => R.state (a+i+1) (j+1) true)
    intro i
    obtain ⟨e,k⟩ := main (a+i) (by omega)
    obtain ⟨e',k'⟩ := main (a+i+1) (by omega)
    exact R.ordinary _ _ e k e' k' (flat (a+i+1) (by omega))
  · let mark i := R.h (m+i) = j ∧ R.kind (m+i) = .no
    have frequ : Often mark := by
      intro i
      obtain ⟨a,ge,hit⟩ := often (m+i)
      refine ⟨a-m,by omega,?_⟩
      unfold mark
      rwa [show m+(a-m)=a by omega]
    obtain ⟨par,ok⟩ := Classical.axiomOfChoice (fun i =>
      R.ancestry (m+i) j room (side _ (Nat.le_add_right m i)))
    exact no_fork_chain P.fair frequ (fun i => R.state (m+i) (j+1)) par
      (fun i => (ok i).1) (fun i => (ok i).2)


/-- The selected histories and the public record at the start of a round.
The previous test column is recorded precisely on a main arrival. -/
structure LowerEntry (n : Nat) (P : Plan T X b) where
  state : Histories P.S
  record : Word
  bounded : ∀ j < n, record j < n
  previous : Option Nat

/-- Result of one finite test, including the actual ancestor of each
retained history used in either recurrent tail. -/
structure LowerAdvance (x y : LowerEntry n P) where
  h : Nat
  kind : Kind
  fit : h+1 < n
  round : Round (x.state.charges P.charge) (y.state.charges P.charge) h kind
  progress : kind = .main → x.record (h+1) ≤ y.record (h+1)
  arrival : kind = .main → y.previous = some h
  ordinary : kind = .main → x.previous = some h → y.record (h+1) = x.record (h+1) →
    Piece P.link (x.state (h+1) true) (y.state (h+1) true) True
  ancestry : ∀ j, j+1 < n → (j < h ∨ (h = j ∧ kind = .no)) →
    ∃ parent : Bool → Bool,
      ((h = j ∧ kind = .no) → ∀ u v, parent u = parent v) ∧
      ∀ u, Piece P.link (x.state (j+1) (parent u)) (y.state (j+1) u) (h = j ∧ kind = .no)

/-- Iterate local history selection and invoke the infinite-tail lemma.
The carrier can include any additional public data for locating the
next test in the actual decorated tree. -/
theorem no_lower_advances {σ : Type} (small : b < n) (entry : σ → LowerEntry n P) (root : σ)
    (step : ∀ s, Nonempty (Σ s', LowerAdvance (entry s) (entry s'))) : False := by
  let next s := Classical.choice (step s)
  let loc : Nat → σ := Nat.rec root (fun _ s => (next s).1)
  let adv (i : Nat) : LowerAdvance (entry (loc i)) (entry (loc (i+1))) := (next _).2
  apply no_rounds (P := P) (n := n) small {
    state := fun i => (entry (loc i)).state
    h := fun i => (adv i).h
    kind := fun i => (adv i).kind
    record := fun i => (entry (loc i)).record
    fit := fun i => (adv i).fit
    bounded := fun i => (entry (loc i)).bounded
    charges := fun i => (adv i).round
    progress := ?_
    ordinary := ?_
    ancestry := fun i => (adv i).ancestry }
  · intro i j eq kind
    subst j
    exact (adv i).progress kind
  · intro i j eq kind eq' kind' flat
    have came := ((adv i).arrival kind).trans (congrArg some eq)
    have old : (entry (loc (i+1))).previous = some (adv (i+1)).h := came.trans (congrArg some eq'.symm)
    simp only [← eq'] at flat ⊢
    exact (adv (i+1)).ordinary kind' old flat

end Cost.Row
