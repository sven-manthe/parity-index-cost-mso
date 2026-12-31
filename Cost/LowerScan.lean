import Cost.LowerRounds
import Cost.LowerDigits

namespace Cost.Row
open Cost.Digits

variable {α : Type} {T : Tree α} {X : Deco} {b : Nat} {P : Plan T X b}

theorem Plan.select {s : P.S} {o : Op} {l : Loc} {mark : Prop}
    (move : Step T X (P.loc s) (P.higher s) o l) (reset : mark → o = .reset) :
    ∃ t, P.loc t = l ∧ P.charge t = o.act (P.charge s) ∧ Piece P.link s t mark := by
  obtain ⟨t, h, c, step⟩ := P.step _ _ _ move
  exact ⟨t, h, c, Piece.single step reset⟩

/-- Histories at digit k. All passed roles are frozen and strictly
ordered at A. Each unpassed role retains the same name as its
ancestor at round entry. -/
structure LowerScan (P : Plan T X b) (entry : Histories P.S) (r : Addr) (k : Nat) where
  state : Histories P.S
  frozen : Histories Bool
  here : ∀ j u, P.loc (state j u) = .digit r k u (frozen j u)
  parent : Nat → Bool → Bool
  follows : ∀ j u, Prefix P.link (entry j (parent j u)) (state j u)
  unpassed : ∀ j, k ≤ j → ∀ u, parent j u = u
  charges : ∀ j u, P.charge (entry j u) ≤ P.charge (state j u)
  zeroFree : k = 0 → ∀ j u, frozen j u = false
  passed : ∀ j < k, ∀ u, frozen j u = true
  ordered : ∀ j < k, P.charge (state j false) < P.charge (state j true)

namespace LowerScan

variable {entry : Histories P.S} {r : Addr} {k p : Nat} {e : Mark}

theorem start (atRow : ∀ j u, P.loc (entry j u) = .row r u)
    (test : X r = .test p e) : Nonempty (LowerScan P entry r 0) := by
  have move (j u) : Step T X (P.loc (entry j u)) (P.higher (entry j u)) .skip (.digit r 0 u false) := by
    rw [atRow]
    exact .enter test
  obtain ⟨states, spec⟩ := Classical.axiomOfChoice (fun j =>
    Classical.axiomOfChoice (fun u => P.select (move j u) (mark := False) False.elim))
  exact ⟨{
    state := states
    frozen := fun _ _ => false
    here := fun j u => (spec j u).1
    parent := fun _ u => u
    follows := fun j u => .inr (spec j u).2.2
    unpassed := fun _ _ _ => rfl
    charges := fun j u => by simp [(spec j u).2.1,Op.act]
    zeroFree := fun _ _ _ => rfl
    passed := fun j lt => False.elim (Nat.not_lt_zero j lt)
    ordered := fun j lt => False.elim (Nat.not_lt_zero j lt)
  }⟩

theorem from_parent (s : LowerScan P entry r k) (j : Nat) (u : Bool) {y : P.S} {mark : Prop}
    (step : Piece P.link (s.state j u) y mark) :
    Piece P.link (entry j (s.parent j u)) y mark := (s.follows j u).extend step

theorem from_unpassed (s : LowerScan P entry r k) (j : Nat) (hj : k ≤ j) (u : Bool)
    {y : P.S} {mark : Prop} (step : Piece P.link (s.state j u) y mark) :
    Piece P.link (entry j u) y mark := by
  have p := s.from_parent j u step
  rwa [s.unpassed j hj u] at p

def Passing (s : LowerScan P entry r k) :=
  ∀ u, s.frozen k u = false ∧ P.higher (s.state k u) = false

/-- On A, the passing role takes the maximizing choice and freezes.
Every other role follows the self-skip on its own actual move. -/
theorem next (s : LowerScan P entry r k) (test : X r = .test p e) (lt : k < p)
    (pass : s.Passing) : Nonempty (LowerScan P entry r (k+1)) := by
  let f j u := s.frozen j u || !(P.higher (s.state j u))
  have frozen (u) : f k u = true := by simp [f,(pass u).2]
  have skip (j u) : ∃ y, P.loc y = .digit r (k+1) u (f j u) ∧
        P.charge y = P.charge (s.state j u) ∧ Piece P.link (s.state j u) y False := by
    apply P.select (o := .skip) ?_ False.elim
    rw [s.here]
    exact .more test lt (.skip (by simp))
  have pay : ∃ y, P.loc y = .digit r (k+1) true true ∧
        P.charge y = P.charge (s.state k false)+1 ∧ Piece P.link (s.state k false) y False := by
    apply P.select (o := .pay) ?_ False.elim
    rw [s.here]
    have move := Step.more (T := T) (hi := P.higher (s.state k false)) test lt
      (Main.pay (name := false) (last := false) (exc := False) (pass false).1 (pass false).2 rfl)
    simpa [(pass false).2] using move
  obtain ⟨pair, parent, spec, order⟩ := choose_ordered_pair
    (Q := fun u y => P.loc y = .digit r (k+1) u true) P.charge (s.state k) false
    (fun u => by simpa [frozen] using skip k u) pay
  obtain ⟨all, hall⟩ := Classical.axiomOfChoice (fun j => Classical.axiomOfChoice (skip j))
  let y j u := if j = k then pair u else all j u
  let f' j u := if j = k then true else f j u
  refine ⟨{
    state := y
    frozen := f'
    here := ?_
    parent := fun j u => s.parent j (if j=k then parent u else u)
    follows := ?_
    unpassed := ?_
    charges := ?_
    zeroFree := by omega
    passed := ?_
    ordered := ?_
  }⟩
  · intro j u
    by_cases eq : j = k
    · simp [eq,y,f',(spec u).1]
    · simp [eq,y,f',(hall j u).1]
  · intro j u
    apply (s.follows j _).step
    by_cases eq : j = k
    · subst j
      simpa [y] using (spec u).2.2
    · simpa [y,eq] using (hall j u).2.2
  · intro j hj u
    rw [ite_eq_right (by omega)]
    exact s.unpassed j (by omega) u
  · intro j u
    apply Nat.le_trans (s.charges j u)
    by_cases eq : j = k
    · subst j
      simpa [y] using (spec u).2.1
    · simp [y,eq,(hall j u).2.1]
  · intro j hj u
    by_cases eq : j = k
    · simp [f',eq]
    · simp [f',eq,f,s.passed j (by omega) u]
  · intro j hj
    by_cases eq : j = k
    · simpa [y,eq] using order
    · simpa [y,eq,(hall j false).2.1,(hall j true).2.1] using s.ordered j (by omega)

end LowerScan
end Cost.Row
