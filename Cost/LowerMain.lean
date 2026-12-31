import Cost.LowerSide
import Cost.Public

namespace Cost.Row
open Cost.Digits

variable {α : Type} {T : Tree α} {X : Deco} {b n : Nat} {P : Plan T X b}
variable {U : Public T n} {x : MatchingEntry U P} {p : Nat} {e : Mark}

namespace LowerScan

structure MainTargets (s : LowerScan P x.state x.addr p) (e : Mark) where
  state : Histories P.S
  here : ∀ j u, P.loc (state j u) = .row (x.addr ++ [e]) u
  round : Round (x.state.charges P.charge) (state.charges P.charge) p .main
  parent : Nat → Bool → Bool
  ancestry : ∀ j ≤ p, ∀ u, Piece P.link (x.state j (parent j u)) (state j u) False
  ordinary : ¬ Exc T X x.addr p e → Piece P.link (x.state (p+1) true) (state (p+1) true) True

/-- At B, select the reversed charge order in the passing role. Earlier
roles retain both frozen histories. Later roles keep a and use the
designated reset into c. -/
theorem main_targets (s : LowerScan P x.state x.addr p)
    (test : X x.addr = .test p e) (pass : s.Passing) :
    Nonempty (MainTargets s e) := by
  classical
  have skip (j u) (ok : ¬ (Exc T X x.addr p e ∧ u = true ∧ s.frozen j u = false ∧
        P.higher (s.state j u) = true)) :
      ∃ y, P.loc y = .row (x.addr ++ [e]) u ∧
        P.charge y = P.charge (s.state j u) ∧ Piece P.link (s.state j u) y False := by
    apply P.select (o := .skip) ?_ False.elim
    rw [s.here]
    exact .main test (.skip (fun h => ok h.2))
  have earlier (j) (lt : j < p) (u) := skip j u (by simp [s.passed j lt u])
  have passSkip (u) := skip p u (by simp [(pass u).2])
  have pay : ∃ y, P.loc y = .row (x.addr ++ [e]) false ∧
      P.charge y = P.charge (s.state p true)+1 ∧ Piece P.link (s.state p true) y False := by
    apply P.select (o := .pay) ?_ False.elim
    rw [s.here]
    exact .main test (.pay (pass true).1 (pass true).2 rfl)
  obtain ⟨pair,parent,hpair,order⟩ := choose_ordered_pair
    (Q := fun u y => P.loc y = .row (x.addr ++ [e]) u) P.charge (s.state p) true passSkip pay
  let src : Bool := if Exc T X x.addr p e then false else true
  have reset (j) : ∃ y, P.loc y = .row (x.addr ++ [e]) true ∧
        P.charge y = 0 ∧ Piece P.link (s.state j src) y True := by
    apply P.select (o := .reset) ?_ (fun _ => rfl)
    rw [s.here]
    refine .main test (.reset rfl ?_)
    by_cases h : Exc T X x.addr p e <;> simp [src,h]
  have low (j) := skip j false (by simp)
  let lo j := Classical.choose (low j)
  let hi j := Classical.choose (reset j)
  let early j (lt : j < p) u := Classical.choose (earlier j lt u)
  have he (j) (lt : j < p) (u) := Classical.choose_spec (earlier j lt u)
  have hl (j) := Classical.choose_spec (low j)
  have hh (j) := Classical.choose_spec (reset j)
  let y j u := if lt : j < p then early j lt u else if j = p then pair u else
    if u then hi j else lo j
  have atEarly (j) (lt : j < p) (u) : y j u = early j lt u := by simp [y,lt]
  have atLast (u) : y p u = pair u := by simp [y]
  have atHi (j) (gt : p < j) : y j true = hi j := by
    simp [y,show ¬ j < p by omega,show j ≠ p by omega]
  have atLo (j) (gt : p < j) : y j false = lo j := by
    simp [y,show ¬ j < p by omega,show j ≠ p by omega]
  refine ⟨{
    state := y
    here := ?_
    round := ?_
    parent := fun j u => s.parent j (if j=p then parent u else u)
    ancestry := ?_
    ordinary := ?_
  }⟩
  · intro j u
    by_cases lt : j < p
    · rw [atEarly j lt]
      exact (he j lt u).1
    by_cases eq : j = p
    · subst j
      rw [atLast]
      exact (hpair u).1
    cases u
    · rw [atLo j (by omega)]
      exact (hl j).1
    · rw [atHi j (by omega)]
      exact (hh j).1
  · refine ⟨?_,?_⟩
    · intro j jlt
      have a : P.charge (y j false) = P.charge (s.state j false) := by
        rw [atEarly j jlt]
        exact (he j jlt false).2.1
      have c : P.charge (y j true) = P.charge (s.state j true) := by
        rw [atEarly j jlt]
        exact (he j jlt true).2.1
      simpa [Histories.charges,a,c] using
        And.intro (s.charges j false) (And.intro (s.charges j true) (s.ordered j jlt))
    · change P.charge (x.state p false) ≤ P.charge (y p false) ∧
        P.charge (x.state p true) ≤ P.charge (y p true) ∧ P.charge (y p true) < P.charge (y p false)
      simp only [atLast]
      exact ⟨Nat.le_trans (s.charges p false) (hpair false).2.1,
        Nat.le_trans (s.charges p true) (hpair true).2.1,order⟩
  · intro j le u
    by_cases eq : j = p
    · subst j
      simpa [atLast] using s.from_parent p (parent u) (hpair u).2.2
    · have lt : j < p := by omega
      simpa [eq,atEarly j lt] using s.from_parent j u (he j lt u).2.2
  · intro ordinary
    rw [atHi (p+1) (by omega)]
    have l := (hh (p+1)).2.2
    have ns : src = true := by simp [src,ordinary]
    have fixed := congrArg (fun u => Piece P.link (s.state (p+1) u) (hi (p+1)) True) ns
    exact s.from_unpassed (p+1) (by omega) true (fixed.mp l)

theorem exit_main (guard : Guard T) (s : LowerScan P x.state x.addr p)
    (test : X x.addr = .test p e) (pass : s.Passing) (valid : Valid T x.addr e)
    (inside : p+1 < n) {d : Nat} (effective : Effective T x.addr e d) (mode : p+2 ≤ d) :
    Nonempty (Σ y : MatchingEntry U P, LowerAdvance x.entry y.entry) := by
  obtain ⟨targets⟩ := s.main_targets test pass
  have stop := selected_live guard x.live valid effective mode
  have record :
      Dominates n (targets.state.charges P.charge) (U.word (x.addr ++ [e])) ∧
        U.word x.addr (p+1) ≤ U.word (x.addr ++ [e]) (p+1) ∧
        (U.word (x.addr ++ [e]) (p+1) = U.word x.addr (p+1) →
          ¬ (e.yes = true ∧ Effective T x.addr e (p+2))) := by
    cases yes : e.yes
    · obtain ⟨_,eq,late⟩ := selected_no U guard x.live valid yes effective mode
      obtain ⟨dom,same⟩ := main_no x.dominates targets.round late
      rw [eq]
      exact ⟨dom,Nat.le_of_eq same.symm,by simp⟩
    · obtain ⟨_,eq⟩ := selected_yes U guard x.live valid yes effective mode
      obtain ⟨dom,ge,strict⟩ := main_yes x.dominates targets.round (k := d-1) (by omega)
      rw [eq]
      refine ⟨dom,ge,fun flat h => ?_⟩
      have := effective.unique h.2
      have := strict flat
      omega
  let y : MatchingEntry U P := {
    addr := x.addr ++ [e]
    live := Live.next x.live valid stop
    state := targets.state
    here := targets.here
    dominates := record.1
    previous := some p
    origin := fun h same => ⟨x.addr,e,rfl,by cases same; exact test,x.live,valid,stop⟩
  }
  refine ⟨⟨y,{
    h := p
    kind := .main
    fit := inside
    round := targets.round
    progress := fun _ => record.2.1
    arrival := fun _ => rfl
    ordinary := ?_
    ancestry := ?_
  }⟩⟩
  · intro _ earlier flat
    apply targets.ordinary
    rintro (mismatch | unit)
    · obtain ⟨prev,mark,eq,sel,live,valid,notStop⟩ := x.origin p earlier
      rw [eq] at mismatch
      exact no_mismatch_same U sel live valid notStop (by omega) mismatch
    · exact record.2.2 flat unit
  · intro j _ hj
    have le : j+1 ≤ p := by
      rcases hj with lt | ⟨_,bad⟩
      · omega
      · cases bad
    exact ⟨targets.parent (j+1),by simp,fun u =>
      (targets.ancestry (j+1) le u).weaken (by simp)⟩

theorem finish_test (guard : Guard T) (small : b < n)
    (test : X x.addr = .test p e) (valid : Valid T x.addr e)
    (inside : p+1 < n) {d : Nat} (effective : Effective T x.addr e d) (mode : p+2 ≤ d)
    {k : Nat} (le : k ≤ p) (s : LowerScan P x.state x.addr k) :
    Nonempty (Σ y : MatchingEntry U P, LowerAdvance x.entry y.entry) := by
  classical
  by_cases pass : s.Passing
  · by_cases eq : k = p
    · subst k
      exact s.exit_main guard test pass valid inside effective mode
    · have lt : k < p := by omega
      obtain ⟨next⟩ := s.next test lt pass
      exact finish_test guard small test valid inside effective mode (by omega) next
  · change ¬ ∀ u, s.frozen k u = false ∧ P.higher (s.state k u) = false at pass
    obtain ⟨u, fail⟩ := Classical.not_forall.mp pass
    cases f : s.frozen k u
    · have high : P.higher (s.state k u) = true := by simpa [f] using fail
      exact s.exit_yes small test le (by omega) u f high
    · have pos : 0 < k := by
        by_cases z : k = 0
        · rw [s.zeroFree z k u] at f
          cases f
        · omega
      exact s.exit_no guard test le (by omega) pos u f
termination_by p-k

end LowerScan

theorem MatchingEntry.advance (guard : Guard T) (legal : Legal T X) (small : b < n)
    (x : MatchingEntry U P) :
    Nonempty (Σ y : MatchingEntry U P, LowerAdvance x.entry y.entry) := by
  cases choice : X x.addr with
  | length =>
    have long := P.length (x.state 0 false) x.addr false (x.here 0 false) choice
    rw [U.width _ x.live] at long
    omega
  | test p e =>
    obtain ⟨later, valid, d, effective, mode⟩ := legal _ x.live p e choice
    have slot := valid.1
    rw [U.width _ x.live] at slot
    obtain ⟨start⟩ := LowerScan.start x.here choice
    exact LowerScan.finish_test guard small choice valid (by omega) effective mode
      (Nat.zero_le p) start

/-- On public width-n matching rows with the stated digit dynamics,
every legal decoration excludes a winning plan at any cap below n. -/
theorem no_plan_below_width (U : Public T n) (guard : Guard T) (legal : Legal T X)
    (small : b < n) : ¬ Nonempty (Plan T X b) := by
  rintro ⟨P⟩
  let root : MatchingEntry U P := {
    addr := []
    live := Live.root
    state := fun _ => P.init
    here := fun _ => P.init_loc
    dominates := by
      intro j _ _
      simp [U.init]
    previous := none
    origin := by simp
  }
  exact no_lower_advances small MatchingEntry.entry root (MatchingEntry.advance guard legal small)

end Cost.Row
