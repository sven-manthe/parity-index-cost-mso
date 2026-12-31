import Cost.PrefixScores

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l : Nat} {A : Aut l} {V : Type}

/-- One whole transition with an accepting side subtree on a fixed
visible input, and no obligation below its continuing endpoint. -/
structure EdgeChoice (A : Aut l) (visible : Fin l → V) (old : InputTree l)
    (δ : Word.Ray) (i : Nat) (q q' : A.Q) where
  letter : Fin l
  sameVisible : visible letter = visible (old (pref δ i))
  sideLetters : InputTree l
  sideState : A.Assignment
  sideVisible : ∀ u, sideRoot δ i <+: u → visible (sideLetters u) = visible (old u)
  sideLegal : ∀ u, sideRoot δ i <+: u →
    A.delta (sideLetters u) (sideState u) (sideState (u++[false])) (sideState (u++[true])) = true
  sideParity : ∀ η : Word.Ray, sideRoot δ i <+: pref η (i+1) →
    MaxEven (fun j => A.priority (sideState (pref η j)))
  move : A.delta letter q
    (if δ i then sideState (sideRoot δ i) else q')
    (if δ i then q' else sideState (sideRoot δ i)) = true

def EdgeChoice.scores {visible : Fin l → V} {t : InputTree l} {δ : Word.Ray}
    {i : Nat} {q q' : A.Q} (a : EdgeChoice A visible t δ i q q')
    (hits : Fin l → Prop) :=
  hits a.letter ∨ ∃ u, sideRoot δ i <+: u ∧ hits (a.sideLetters u)

/-- Glue all the edge choices of an interval, using its one coherent
sequence of cut states and the supplied old endpoint states. -/
theorem realize_edges {t : InputTree l} {ρ : A.Assignment} (visible : Fin l → V)
    (I : Interval) (q : Nat → A.Q) (start : q I.lo = ρ I.start) (finish : q I.hi = ρ I.finish)
    (step : ∀ j, I.lo ≤ j → j < I.hi → EdgeChoice A visible t I.ray j (q j) (q (j+1))) :
    ∃ p : Patch A visible t ρ I, ∀ j lo hi hits, (step j lo hi).scores hits →
      Scores hits p.letters I.ray j := by
  classical
  let siteValue j (lo : I.lo ≤ j) (hi : j < I.hi) (u : Addr) : Fin l × A.Q :=
    if u = pref I.ray j then ((step j lo hi).letter,q j)
    else ((step j lo hi).sideLetters u,(step j lo hi).sideState u)
  let data (u : Addr) : Fin l × A.Q :=
    if owns : I.Own u then
      siteValue (Classical.choose (owned_site owns)) (Classical.choose_spec (owned_site owns)).1
        (Classical.choose_spec (owned_site owns)).2.1 u
    else (t u,ρ u)
  let letters u := (data u).1
  let states u := (data u).2
  have dataAt {j u} (lo : I.lo ≤ j) (hi : j < I.hi) (mem : ScoreSite I.ray j u) :
      data u = siteValue j lo hi u := by
    have owns := site_owned lo hi mem
    have eq := site_unique (Classical.choose_spec (owned_site owns)).2.2 mem
    simp only [data,dite_eq_left owns]
    congr 1
  have atSource j (lo : I.lo ≤ j) (hi : j < I.hi) :
      letters (pref I.ray j) = (step j lo hi).letter ∧ states (pref I.ray j) = q j := by
    have eq := dataAt lo hi (.inl rfl)
    simp [siteValue] at eq
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have atSide j (lo : I.lo ≤ j) (hi : j < I.hi) u (h : sideRoot I.ray j <+: u) :
      letters u = (step j lo hi).sideLetters u ∧ states u = (step j lo hi).sideState u := by
    have ne : u ≠ pref I.ray j := by
      intro eq
      rw [eq] at h
      have := h.length_le
      simp [sideRoot] at this
      omega
    have eq := dataAt lo hi (.inr h)
    simp [siteValue,ne] at eq
    exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  have finishState : states I.finish = ρ I.finish := by
    have notOwn : ¬ I.Own I.finish := fun h => h.2 ⟨[],by simp⟩
    simp [states,data,notOwn]
  have continuing j (lo : I.lo ≤ j) (hi : j < I.hi) :
      states (pref I.ray j ++ [I.ray j]) = q (j+1) := by
    rw [← Odd.pref_succ]
    by_cases next : j+1 < I.hi
    · exact (atSource _ (by omega) next).2
    · have eq : j+1 = I.hi := by omega
      rw [eq,finish]
      exact finishState
  have other j (lo : I.lo ≤ j) (hi : j < I.hi) :
      states (pref I.ray j ++ [!I.ray j]) = (step j lo hi).sideState (sideRoot I.ray j) :=
    (atSide _ lo hi _ ⟨[],by simp [sideRoot]⟩).2
  refine ⟨{
    letters := letters
    state := states
    sameVisible := ?_
    legal := ?_
    start := (atSource I.lo (Nat.le_refl _) I.h).2.trans start
    finish := finishState
    parity := ?_
  },?_⟩
  · intro u own
    obtain ⟨j,lo,hi,rfl | side⟩ := owned_site own
    · rw [(atSource j lo hi).1]
      exact (step j lo hi).sameVisible
    · rw [(atSide j lo hi u side).1]
      exact (step j lo hi).sideVisible _ side
  · intro u own
    obtain ⟨j,lo,hi,rfl | side⟩ := owned_site own
    · rw [(atSource j lo hi).1,(atSource j lo hi).2]
      have m := (step j lo hi).move
      have straight := continuing j lo hi
      have opposite := other j lo hi
      cases h : I.ray j <;> simp [h] at straight opposite m
      · rw [straight,opposite]
        exact m
      · rw [opposite,straight]
        exact m
    · rw [(atSide j lo hi u side).1,(atSide j lo hi u side).2,
        (atSide j lo hi _ (side.trans (List.prefix_append _ [false]))).2,
        (atSide j lo hi _ (side.trans (List.prefix_append _ [true]))).2]
      exact (step j lo hi).sideLegal _ side
  · intro η hit
    obtain ⟨k,late,own⟩ := hit
    obtain ⟨j,lo,hi,hsite⟩ := owned_site own
    have side : sideRoot I.ray j <+: pref η k := by
      rcases hsite with eq | side
      · have := congrArg List.length eq
        simp at this
        omega
      · exact side
    have goes : sideRoot I.ray j <+: pref η (j+1) :=
      Interval.prefix_order side (Interval.pref_prefix _ (by omega)) (by simp [sideRoot])
    exact maxEven_agree_after ((step j lo hi).sideParity η goes) (n := k)
      (fun z hz => congrArg A.priority
        (atSide j lo hi _ (side.trans (Interval.pref_prefix _ hz))).2)
  · intro j lo hi hits h
    rcases h with here | ⟨u,side,mark⟩
    · exact ⟨_,.inl rfl,by simpa only [(atSource j lo hi).1] using here⟩
    · exact ⟨u,.inr side,by simpa only [(atSide j lo hi u side).1] using mark⟩

end Cost.Prefix
