import Cost.LowerScan

namespace Cost.Row
open Cost.Digits

variable {α : Type} {T : Tree α} {X : Deco} {b n : Nat} {P : Plan T X b}

structure MatchingEntry (U : Public T n) (P : Plan T X b) where
  addr : Addr
  live : Live T addr
  state : Histories P.S
  here : ∀ j u, P.loc (state j u) = .row addr u
  dominates : Dominates n (state.charges P.charge) (U.word addr)
  previous : Option Nat
  origin : ∀ h, previous = some h →
    ∃ r e, addr = r ++ [e] ∧ X r = .test h e ∧ Live T r ∧ Valid T r e ∧ ¬ T.stop r e

def MatchingEntry.entry {U : Public T n} (s : MatchingEntry U P) : LowerEntry n P where
  state := s.state
  record := U.word s.addr
  bounded := U.bound _ s.live
  previous := s.previous

namespace LowerScan

variable {entry : Histories P.S} {r : Addr} {k p : Nat} {e : Mark}

structure SideTargets (s : LowerScan P entry r k) (source yes : Bool) (o : Op) where
  state : Histories P.S
  here : ∀ j u, P.loc (state j u) = dest T r ⟨yes,k⟩ u
  early : ∀ j < k, ∀ u, P.charge (state j u) = P.charge (s.state j false) ∧
    Piece P.link (entry j (s.parent j false)) (state j u) False
  late : ∀ j ≥ k, ∀ u, P.charge (state j u) = o.act (P.charge (s.state k source)) ∧
    Piece P.link (entry k source) (state j u) (o = .reset)

/-- An actual side reply from the deviating history fills every pending
role. Frozen earlier roles each copy their own a history by skips. -/
theorem side_targets (s : LowerScan P entry r k) (test : X r = .test p e) (le : k ≤ p)
    {source yes : Bool} {o : Op}
    (dev : Side source (s.frozen k source) (P.higher (s.state k source)) yes o) :
    Nonempty (SideTargets s source yes o) := by
  have move (u) : Step T X (P.loc (s.state k source)) (P.higher (s.state k source))
        o (dest T r ⟨yes,k⟩ u) := by
    rw [s.here]
    exact .side test le dev
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice (fun u => P.select (move u) id)
  have earlier (j) (lt : j < k) (u) :
      ∃ y, P.loc y = dest T r ⟨yes,k⟩ u ∧
        P.charge y = P.charge (s.state j false) ∧ Piece P.link (s.state j false) y False := by
    apply P.select (o := .skip) ?_ False.elim
    rw [s.here]
    exact .side test le (.skip (s.passed j lt false) rfl yes)
  let earlierState j (lt : j < k) u := Classical.choose (earlier j lt u)
  have hs (j) (lt : j < k) (u) := Classical.choose_spec (earlier j lt u)
  let y j u := if h : j < k then earlierState j h u else z u
  refine ⟨{
    state := y
    here := ?_
    early := ?_
    late := ?_
  }⟩
  · intro j u
    by_cases h : j < k
    · simpa [y,h,earlierState] using (hs j h u).1
    · simpa [y,h] using (hz u).1
  · intro j h u
    simpa [y,h,earlierState] using
      And.intro (hs j h u).2.1 (s.from_parent j false (hs j h u).2.2)
  · intro j h u
    simpa [y,show ¬ j < k by omega] using
      And.intro (hz u).2.1 (s.from_unpassed k (Nat.le_refl _) source (hz u).2.2)

variable {U : Public T n} {x : MatchingEntry U P}
theorem exit_no (guard : Guard T) (s : LowerScan P x.state x.addr k)
    (test : X x.addr = .test p e) (le : k ≤ p) (inside : k+1 < n) (pos : 0 < k)
    (source : Bool) (frozen : s.frozen k source = true) :
    Nonempty (Σ y : MatchingEntry U P, LowerAdvance x.entry y.entry) := by
  obtain ⟨targets⟩ := s.side_targets test le (Side.reset frozen)
  let mark : Mark := ⟨false,k⟩
  have valid : Valid T x.addr mark := ⟨by change k < T.len x.addr; rw [U.width _ x.live]; omega,fun _ => pos⟩
  have clearStop : ¬ T.stop x.addr mark := by
    intro stop
    have := (guard.stop _ _ x.live valid stop).1
    cases this
  have live := Live.next x.live valid clearStop
  have word := U.no _ k x.live pos (by omega)
  have compare : Round (x.state.charges P.charge) (targets.state.charges P.charge) (k-1) .no := by
    have early (j) (hj : j < k) := targets.early j hj
    refine ⟨?_,?_⟩
    · intro j hj
      have a := (early j (by omega) false).1
      have c := (early j (by omega) true).1
      exact ⟨Nat.le_trans (s.charges j false) (Nat.le_of_eq a.symm),by simp [Histories.charges,a,c]⟩
    · have a := (early (k-1) (by omega) false).1
      have c := (early (k-1) (by omega) true).1
      exact ⟨Nat.le_trans (s.charges (k-1) false) (Nat.le_of_eq a.symm),by simp [Histories.charges,a,c]⟩
  let y : MatchingEntry U P := {
    addr := x.addr ++ [mark]
    live := live
    state := targets.state
    here := fun j u => by
      change P.loc (targets.state j u) = .row (x.addr ++ [mark]) u
      have eq : P.loc (targets.state j u) = dest T x.addr mark u := targets.here j u
      simpa [dest,clearStop] using eq
    dominates := by
      change Dominates n (targets.state.charges P.charge) (U.word (x.addr ++ [mark]))
      rw [show mark = ⟨false,k⟩ from rfl,word]
      exact side_no x.dominates compare
    previous := none
    origin := by simp
  }
  refine ⟨⟨y,{
    h := k-1
    kind := .no
    fit := by omega
    round := compare
    progress := by simp
    arrival := by simp
    ordinary := by simp
    ancestry := ?_
  }⟩⟩
  intro j _ hj
  by_cases lt : j < k-1
  · refine ⟨fun _ => s.parent (j+1) false,fun _ _ _ => rfl,fun u => ?_⟩
    exact ((targets.early (j+1) (by omega) u).2).weaken (by omega)
  · have eq : j+1 = k := by rcases hj with h | h <;> omega
    refine ⟨fun _ => source,fun _ _ _ => rfl,fun u => ?_⟩
    rw [eq]
    exact ((targets.late k (Nat.le_refl _) u).2).weaken (fun _ => rfl)

theorem exit_yes (s : LowerScan P x.state x.addr k)
    (small : b < n) (test : X x.addr = .test p e) (le : k ≤ p) (inside : k+1 < n)
    (source : Bool) (free : s.frozen k source = false) (hi : P.higher (s.state k source) = true) :
    Nonempty (Σ y : MatchingEntry U P, LowerAdvance x.entry y.entry) := by
  obtain ⟨targets⟩ := s.side_targets test le (Side.pay free hi)
  have compare : Round (x.state.charges P.charge) (targets.state.charges P.charge) k .yes := by
    refine ⟨?_,?_⟩
    · intro j hj
      have a := (targets.early j hj false).1
      have c := (targets.early j hj true).1
      exact ⟨Nat.le_trans (s.charges j false) (Nat.le_of_eq a.symm),by simp [Histories.charges,a,c]⟩
    · have a := (targets.late k (Nat.le_refl _) false).1
      have c := (targets.late k (Nat.le_refl _) true).1
      change min (P.charge (x.state k false)) (P.charge (x.state k true)) <
        P.charge (targets.state k false) ∧
        P.charge (targets.state k false) = P.charge (targets.state k true)
      refine ⟨?_,a.trans c.symm⟩
      have ch := s.charges k source
      cases source <;> simp [Op.act] at a ch ⊢ <;> omega
  obtain ⟨⟨pivot, piv⟩, dominates⟩ := side_yes x.dominates compare (by omega)
    (fun j _ => Nat.lt_of_le_of_lt (P.cap (targets.state j false)) small)
  let mark : Mark := ⟨true,k⟩
  have valid : Valid T x.addr mark := ⟨by change k < T.len x.addr; rw [U.width _ x.live]; omega,by simp [mark]⟩
  have clearStop : ¬ T.stop x.addr mark := fun stop =>
    (U.stop _ k x.live (by omega)).mp stop ⟨pivot,piv⟩
  have live := Live.next x.live valid clearStop
  have word := U.yes _ k pivot x.live (by omega) piv
  let y : MatchingEntry U P := {
    addr := x.addr ++ [mark]
    live := live
    state := targets.state
    here := fun j u => by
      change P.loc (targets.state j u) = .row (x.addr ++ [mark]) u
      have eq : P.loc (targets.state j u) = dest T x.addr mark u := targets.here j u
      simpa [dest,clearStop] using eq
    dominates := by
      change Dominates n (targets.state.charges P.charge) (U.word (x.addr ++ [mark]))
      rw [show mark = ⟨true,k⟩ from rfl,word]
      exact dominates pivot piv
    previous := none
    origin := by simp
  }
  refine ⟨⟨y,{
    h := k
    kind := .yes
    fit := inside
    round := compare
    progress := by simp
    arrival := by simp
    ordinary := by simp
    ancestry := ?_
  }⟩⟩
  intro j _ hj
  have le : j+1 ≤ k := by
    rcases hj with h | ⟨_,h⟩
    · omega
    · cases h
  by_cases lt : j+1 < k
  · refine ⟨fun _ => s.parent (j+1) false,fun _ _ _ => rfl,fun u => ?_⟩
    exact ((targets.early (j+1) lt u).2).weaken (by simp)
  · have eq : j+1 = k := by omega
    refine ⟨fun _ => source,fun _ _ _ => rfl,fun u => ?_⟩
    rw [eq]
    exact ((targets.late k (Nat.le_refl _) u).2).weaken (by simp)

end LowerScan
end Cost.Row
