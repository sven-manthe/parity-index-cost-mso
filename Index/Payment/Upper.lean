import Index.Payment.Execution
import Index.Payment.Register

namespace Index.Payment

/-- The state is one less than the least offer since the last mark,
with N denoting the empty history. Pay precisely on new minima. -/
def minimumController (N : Nat) : Controller N (Fin (N+1)) where
  initial := ⟨N,Nat.lt_succ_self N⟩
  pay _ m d := decide (d ≤ m.val)
  update _ m d _ mark :=
    if mark then ⟨N,Nat.lt_succ_self N⟩
    else ⟨min m.val (d-1),Nat.lt_of_le_of_lt (Nat.min_le_left ..) m.isLt⟩

private theorem reserve {N K : Nat} {c : Config (Fin (N+1))} {q : Nat}
    (h : Reach (minimumController N) K c q) : q + c.2.val ≤ N := by
  induction h with
  | root => simp [minimumController]
  | @step c q d yes mark h legal live ih =>
    have pos := legal.1
    cases mark with
    | true => simp [next, minimumController]
    | false =>
      simp [next,minimumController,bit]
      split <;> omega

theorem minimum_payments_bound (N K : Nat) (c : Config (Fin (N+1))) (q : Nat)
    (h : Reach (minimumController N) K c q) (d : Nat) (yes : Bool)
    (legal : Legal (minimumController N) c d yes) :
    q + bit ((minimumController N).pay c.1 c.2 d) ≤ N := by
  have := reserve h
  have pos := legal.1
  simp [minimumController,bit]
  split <;> omega

private def Recurs (s : Nat → Nat) (d : Nat) : Prop :=
  ∀ n, ∃ i, n ≤ i ∧ s i = d

private theorem recurring_bounded (s : Nat → Nat) (N : Nat)
    (bounds : ∀ i, 0 < s i ∧ s i ≤ N) : ∃ d, Recurs s d := by
  classical
  by_cases h : ∃ d, Recurs s d
  · exact h
  · have absent : ∀ d, ∃ n, ∀ i, n ≤ i → s i ≠ d := by
      intro d
      have hd : ¬ Recurs s d := fun hr => h ⟨d, hr⟩
      simp only [Recurs, Classical.not_forall, not_exists, not_and] at hd
      exact hd
    have allAbsent : ∀ k, ∃ n, ∀ i, n ≤ i → k < s i := by
      intro k
      induction k with
      | zero => exact ⟨0, fun i _ => (bounds i).1⟩
      | succ k ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨m, hm⟩ := absent (k + 1)
        refine ⟨max n m, fun i hi => ?_⟩
        have hni := hn i (Nat.le_trans (Nat.le_max_left _ _) hi)
        have hmi := hm i (Nat.le_trans (Nat.le_max_right _ _) hi)
        omega
    obtain ⟨n, hn⟩ := allAbsent N
    exact False.elim (Nat.not_lt_of_ge (bounds n).2 (hn n (Nat.le_refl _)))

private theorem small_absent (s : Nat → Nat) (d : Nat)
    (least : ∀ j, j < d → ¬ Recurs s j) : ∃ n, ∀ i, n ≤ i → d ≤ s i := by
  classical
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨n, hn⟩ := ih (fun j hj => least j (by omega))
    have hd := least d (Nat.lt_succ_self _)
    simp only [Recurs, Classical.not_forall, not_exists, not_and] at hd
    obtain ⟨m, hm⟩ := hd
    refine ⟨max n m, fun i hi => ?_⟩
    have hni := hn i (Nat.le_trans (Nat.le_max_left _ _) hi)
    have hmi := hm i (Nat.le_trans (Nat.le_max_right _ _) hi)
    omega

private theorem eventual_constant (s : Nat → Nat) (n B : Nat)
    (bound : ∀ i, s i ≤ B) (inc : ∀ i, n ≤ i → s i ≤ s (i + 1)) :
    ∃ m, n ≤ m ∧ ∀ i, m ≤ i → s i = s m := by
  have hmono : ∀ i j, n ≤ i → i ≤ j → s i ≤ s j := by
    intro i j hni hij
    induction j with
    | zero =>
      have he : i = 0 := by omega
      exact he ▸ Nat.le_refl _
    | succ j ih =>
      by_cases h : i ≤ j
      · exact Nat.le_trans (ih h) (inc j (by omega))
      · have : i = j + 1 := by omega
        subst i
        exact Nat.le_refl _
  obtain ⟨k, _, ⟨m, hnm, hkm⟩, hmin⟩ := leastIndex
    (P := fun k => ∃ m, n ≤ m ∧ B - s m = k) (B - s n) ⟨n, Nat.le_refl _, rfl⟩
  refine ⟨m, hnm, fun i hi => ?_⟩
  have hm := hmono m i hnm hi
  have hb := bound i
  have hmb := bound m
  by_cases h : B - s i < k
  · exact False.elim (hmin _ h ⟨i, by omega, rfl⟩)
  · omega

theorem minimum_coBuchi (N K : Nat) :
    ¬ InfiniteExecution (minimumController N) K := by
  classical
  intro hrun
  obtain ⟨run, marks, _, _, hstep, hmarks⟩ := hrun
  let offer := fun i => Classical.choose (hstep i)
  let yes := fun i => Classical.choose (Classical.choose_spec (hstep i))
  have step : ∀ i, ∃ legal : Legal (minimumController N) (run i).config (offer i) (yes i),
      ∃ live : BeforeSink K (run i).config.1 (offer i) (yes i),
      run (i + 1) = (run i).advance (offer i) (yes i) (marks i) legal live :=
    fun i => Classical.choose_spec (Classical.choose_spec (hstep i))
  have bounds : ∀ i, 0 < offer i ∧ offer i ≤ N := by
    intro i
    obtain ⟨h, _, _⟩ := step i
    exact ⟨h.1, h.2.1⟩
  have publicStep (i : Nat) : (run (i + 1)).config.1 =
      (offer i, yes i) :: (run i).config.1 := by
    obtain ⟨legal, live, h⟩ := step i
    rw [h]
    rfl
  have memoryStep (i : Nat) : (run (i + 1)).config.2.val =
      if marks i then N else min (run i).config.2.val (offer i - 1) := by
    obtain ⟨legal, live, h⟩ := step i
    rw [h]
    cases mark : marks i <;> rfl
  obtain ⟨d₀, hd₀⟩ := recurring_bounded offer N bounds
  obtain ⟨d, _, hrec, hleast⟩ := leastIndex (P := Recurs offer) d₀ hd₀
  obtain ⟨s, hs⟩ := small_absent offer d hleast
  let count := fun i => tally d (run i).config.1
  have inc : ∀ i, s ≤ i → count i ≤ count (i + 1) := by
    intro i hi
    have h := hs i hi
    change tally d (run i).config.1 ≤ tally d (run (i + 1)).config.1
    rw [publicStep]
    simp [tally, Nat.not_lt_of_ge h]
  obtain ⟨t, hst, hstable⟩ := eventual_constant count s (d * K)
    (fun i => reachable_tally (run i).reaches d) inc
  have noYes : ∀ i, t ≤ i → offer i = d → yes i = false := by
    intro i hi hd
    have he : count (i + 1) = count i :=
      (hstable (i + 1) (by omega)).trans (hstable i hi).symm
    change tally d (run (i + 1)).config.1 = tally d (run i).config.1 at he
    rw [publicStep, hd] at he
    cases hy : yes i with
    | false => rfl
    | true => simp [tally, hy] at he
  obtain ⟨m, hm, hmark⟩ := hmarks t
  obtain ⟨u, hu, hud⟩ := hrec (m + 1)
  obtain ⟨j, _, ⟨hjm, hjd⟩, hfirst⟩ := leastIndex
    (P := fun i => m + 1 ≤ i ∧ offer i = d) u ⟨hu, hud⟩
  -- At the first d after the mark, every intervening offer was larger.
  have missing : ∀ i, m + 1 ≤ i → i ≤ j → d ≤ (run i).config.2.val := by
    have dn := (bounds j).2
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi hj
      rw [memoryStep]
      by_cases hbase : i = m
      · subst i
        rw [hmark]
        simp only [ite_true]
        omega
      have hmi : m + 1 ≤ i := by omega
      have hne : offer i ≠ d := fun h => hfirst i (by omega) ⟨hmi, h⟩
      have ge := hs i (by omega)
      have prev := ih hmi (by omega)
      split <;> omega
  have hmiss := missing j hjm (Nat.le_refl _)
  obtain ⟨legal, _, _⟩ := step j
  have hpaid : (minimumController N).pay (run j).config.1 (run j).config.2 (offer j) = true := by
    simp [minimumController, hjd, hmiss]
  have hyes := legal.2.2 hpaid
  rw [noYes j (by omega) hjd] at hyes
  contradiction

/-- The round-model memory trade-off. The stopping threshold uses K
throughout. Eve's strategy paying on new minima keeps peak N, while a controller
with at most N private states has a legal play losing at peak K. -/
theorem round_memory_tradeoff (N K : Nat) :
    (∀ c q, Reach (minimumController N) K c q → ∀ d yes,
      Legal (minimumController N) c d yes →
      q + bit ((minimumController N).pay c.1 c.2 d) ≤ N) ∧
    ¬ InfiniteExecution (minimumController N) K ∧
    (∀ (Mem : Type) (S : Controller N Mem) (encode : Mem → Fin N),
      Function.Injective encode → PaymentOverflow S K ∨ InfiniteExecution S K) :=
  ⟨minimum_payments_bound N K, minimum_coBuchi N K,
    fun _ S encode injective => round_lower_bound S K encode injective⟩

/-- The arena uses stopping parameter K. The proposed winning peak P
is independent of K, including on the payment that enters the sink. -/
def Wins {N : Nat} {Mem : Type} (S : Controller N Mem) (K P : Nat) : Prop :=
  (∀ c q, Reach S K c q → ∀ d yes, Legal S c d yes →
    q + bit (S.pay c.1 c.2 d) ≤ P) ∧ ¬ InfiniteExecution S K

/-- Sharp at every relaxed peak K ≥ N. The controller may consult the
entire public word for both its decision and its update. -/
theorem sharp_round_bound {N K : Nat} (relax : N ≤ K) (m : Nat) :
    (∃ (Mem : Type) (S : Controller N Mem) (code : Mem → Fin m),
      Function.Injective code ∧ Wins S K K) ↔ N < m := by
  obtain ⟨bound,quiet,lower⟩ := round_memory_tradeoff N K
  constructor
  · rintro ⟨Mem,S,code,inj,peak,good⟩
    apply Nat.lt_of_not_ge
    intro small
    let enc : Mem → Fin N := fun a => ⟨(code a).val,Nat.lt_of_lt_of_le (code a).isLt small⟩
    have einj : Function.Injective enc :=
      fun _ _ e => inj (Fin.ext (congrArg (@Fin.val N) e))
    rcases lower Mem S enc einj with overflow | bad
    · exact (overflow_iff_not_peak S K).mp overflow peak
    exact good bad
  · intro enough
    exact ⟨Fin (N+1), minimumController N, Fin.castLE enough,
      fun _ _ e => Fin.ext (congrArg (@Fin.val m) e),
      fun c q h d y l => Nat.le_trans (bound c q h d y l) relax, quiet⟩

end Index.Payment
