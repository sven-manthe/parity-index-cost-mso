import Index.Payment.Lower

namespace Index.Payment

variable {N K : Nat} {Mem : Type} {S : Controller N Mem}

/-- Ordinary round-by-round execution. The initial lane contains the root
and charge zero, and each edge has a legal offer, answer and mark. -/
def InfiniteExecution (S : Controller N Mem) (K : Nat) : Prop :=
  ∃ (run : Nat → Lane S K) (marks : Nat → Bool),
    (run 0).config = ([], S.initial) ∧ (run 0).charge = 0 ∧
    (∀ n, ∃ d yes, ∃ legal : Legal S (run n).config d yes,
      ∃ live : BeforeSink K (run n).config.1 d yes,
      run (n + 1) = (run n).advance d yes (marks n) legal live) ∧
    ∀ n, ∃ i, n ≤ i ∧ marks i = true

private inductive SizedPath (S : Controller N Mem) (K : Nat) :
    Nat → Bool → Live S K → Live S K → Prop
  | empty (c) : SizedPath S K 0 false c c
  | cons {c b a mark later n} :
    Edge S K mark b a → SizedPath S K n later c b →
    SizedPath S K (n + 1) (mark || later) c a

private theorem path_sized {a b : Live S K} {mark}
    (p : Path S K mark b a) : ∃ n, SizedPath S K n mark b a := by
  induction p with
  | empty => exact ⟨0, .empty _⟩
  | cons e _ ih =>
    obtain ⟨n, pn⟩ := ih
    exact ⟨n + 1, .cons e pn⟩

private theorem sized_uncons {a b : Live S K} {n flag}
    (p : SizedPath S K n flag b a) (hf : flag = true) :
    ∃ c mark later m, Edge S K mark c a ∧ SizedPath S K m later b c ∧
      n = m + 1 ∧ (mark || later) = true := by
  cases p with
  | empty => simp at hf
  | cons e p => exact ⟨_, _, _, _, e, p, rfl, hf⟩

private theorem sized_forget {a b : Live S K} {mark n}
    (p : SizedPath S K n mark b a) : Path S K mark b a := by
  induction p with
  | empty => exact .empty _
  | cons e _ ih => exact .cons e ih

private def Tail (c : Live S K) : Prop :=
  ∃ run : Nat → Live S K, run 0 = c ∧
    ∀ n, Marked S K (run (n + 1)) (run n)

private def Good (c : Live S K) : Prop :=
  ∃ b mark, Path S K mark b c ∧ Tail b

private theorem tail_next {c : Live S K} (h : Tail c) :
    ∃ b, Marked S K b c ∧ Tail b := by
  obtain ⟨run, h0, hrun⟩ := h
  exact ⟨run 1, h0 ▸ hrun 0, fun n => run (n + 1), rfl, fun n => hrun (n + 1)⟩

private theorem good_path {c : Live S K} (h : Good c) :
    ∃ n b, SizedPath S K n true b c ∧ Tail b := by
  obtain ⟨b, mark, p, hb⟩ := h
  obtain ⟨b', pb', ht⟩ := tail_next hb
  have p' : Path S K true b' c := by
    simpa using path_append S p (show Path S K true b' b from pb')
  obtain ⟨n, pn⟩ := path_sized p'
  exact ⟨n, b', pn, ht⟩

private def Minimal (x : Lane S K) (n : Nat) : Prop :=
  (∃ b, SizedPath S K n true b x.live ∧ Tail b) ∧
    ∀ m < n, ¬ ∃ b, SizedPath S K m true b x.live ∧ Tail b

private theorem minimize (x : Lane S K) (h : Good x.live) : ∃ n, Minimal x n := by
  obtain ⟨n, witness⟩ := good_path h
  obtain ⟨m, _, hm, hmin⟩ := leastIndex (P := fun n => ∃ b, SizedPath S K n true b x.live ∧ Tail b) n witness
  exact ⟨m, hm, hmin⟩

private theorem minimal_step {x : Lane S K} {n} (hn : Minimal x n) :
    ∃ (y : Lane S K) (mark : Bool) (m : Nat),
      Minimal y m ∧ (mark = false → m < n) ∧
      ∃ d yes, ∃ legal : Legal S x.config d yes,
        ∃ live : BeforeSink K x.config.1 d yes,
        y = x.advance d yes mark legal live := by
  obtain ⟨b, p, ht⟩ := hn.1
  obtain ⟨c, mark, later, k, e, p', hk, hmark⟩ := sized_uncons p rfl
  cases e with
  | round legal live eq =>
    let y := x.advance _ _ mark legal live
    have hc : c = y.live := Subtype.ext eq
    rw [hc] at p'
    obtain ⟨m, hm⟩ := minimize y ⟨b, later, sized_forget p', ht⟩
    refine ⟨y, mark, m, hm, ?_, _, _, legal, live, rfl⟩
    intro hu
    have hl : later = true := by simpa [hu] using hmark
    subst later
    have hmk : m ≤ k := by
      by_cases h : k < m
      · exact False.elim (hm.2 k h ⟨b, p', ht⟩)
      · omega
    omega

private theorem reach_path {c : Config Mem} {q : Nat} (h : Reach S K c q) :
    ∃ mark, Path S K mark ⟨c, q, h⟩ ⟨([], S.initial), 0, .root⟩ := by
  induction h with
  | root => exact ⟨false, .empty _⟩
  | @step c q d yes mark h legal live ih =>
    obtain ⟨m, path⟩ := ih
    have e : Edge S K mark
        ⟨next S c d yes mark, _, .step mark h legal live⟩ ⟨c, q, h⟩ :=
      .round legal live rfl
    exact ⟨m || (mark || false), path_append S path (.cons e (.empty _))⟩

private structure Scheduler (S : Controller N Mem) (K : Nat) where
  lane : Lane S K
  distance : Nat
  minimal : Minimal lane distance

private def Scheduled (a b : Scheduler S K) (mark : Bool) : Prop :=
  (mark = false → b.distance < a.distance) ∧
    ∃ d yes, ∃ legal : Legal S a.lane.config d yes,
      ∃ live : BeforeSink K a.lane.config.1 d yes,
      b.lane = a.lane.advance d yes mark legal live

private theorem scheduler_next (a : Scheduler S K) :
    ∃ b : Scheduler S K, ∃ mark, Scheduled a b mark := by
  obtain ⟨y, mark, m, hm, hd, he⟩ := minimal_step a.minimal
  exact ⟨⟨y, m, hm⟩, mark, hd, he⟩

theorem infinitelyMarked_execution (h : InfinitelyMarked S K) :
    InfiniteExecution S K := by
  classical
  obtain ⟨run, hrun⟩ := h
  obtain ⟨q, hq⟩ := (run 0).property
  obtain ⟨mark, fromRoot⟩ := reach_path hq
  let root : Lane S K := ⟨([], S.initial), 0, .root⟩
  obtain ⟨n, hn⟩ := minimize root ⟨run 0, mark, fromRoot, run, rfl, hrun⟩
  let a : Scheduler S K := ⟨root, n, hn⟩
  let next := fun x : Scheduler S K => Classical.choose (scheduler_next x)
  let flag := fun x : Scheduler S K => Classical.choose (Classical.choose_spec (scheduler_next x))
  let seq : Nat → Scheduler S K := fun n => Nat.rec a (fun _ x => next x) n
  have hs : ∀ i, Scheduled (seq i) (seq (i + 1)) (flag (seq i)) :=
    fun i => Classical.choose_spec (Classical.choose_spec (scheduler_next (seq i)))
  refine ⟨fun i => (seq i).lane, fun i => flag (seq i), rfl, rfl, fun i => (hs i).2, ?_⟩
  have recurs : ∀ k i, (seq i).distance = k →
      ∃ j, i ≤ j ∧ flag (seq j) = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      cases hflag : flag (seq i) with
      | true => exact ⟨i, Nat.le_refl _, hflag⟩
      | false =>
        have hd := (hs i).1 hflag
        obtain ⟨j, hj, hj'⟩ := ih (seq (i + 1)).distance (by omega) (i + 1) rfl
        exact ⟨j, by omega, hj'⟩
  exact fun i => recurs (seq i).distance i rfl

/-- A legal answer whose payment takes the charge above the proposed bound.
The answer may enter the good sink. -/
def PaymentOverflow (S : Controller N Mem) (K : Nat) : Prop :=
  ∃ c q, Reach S K c q ∧ ∃ d yes, Legal S c d yes ∧
    K < q + bit (S.pay c.1 c.2 d)

theorem overflow_iff_not_peak (S : Controller N Mem) (K : Nat) :
    PaymentOverflow S K ↔ ¬ Peak S K := by
  classical
  simp only [PaymentOverflow, Peak, Classical.not_forall]
  constructor
  · intro ⟨c, q, hr, d, yes, hl, ho⟩
    exact ⟨c, q, hr, d, yes, hl, Nat.not_le.mpr ho⟩
  · intro ⟨c, q, hr, d, yes, hl, ho⟩
    exact ⟨c, q, hr, d, yes, hl, Nat.lt_of_not_ge ho⟩

/-- At every prescribed peak, either some reachable payment overflows or
there is an infinite legal play from the root with infinitely many marks.
The injection allows any controller with at most N private states. -/
theorem round_lower_bound (S : Controller N Mem) (K : Nat)
    (encode : Mem → Fin N) (injective : Function.Injective encode) :
    PaymentOverflow S K ∨ InfiniteExecution S K := by
  classical
  by_cases hp : Peak S K
  · exact Or.inr (infinitelyMarked_execution (no_winning_controller S K encode injective hp))
  · exact Or.inl ((overflow_iff_not_peak S K).mpr hp)

end Index.Payment
