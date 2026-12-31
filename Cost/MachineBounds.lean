import Cost.MachineCycle

/-! Running-time inequalities and both external comparisons at the level
of cap predicates. The only hypotheses on the row game are the width
estimates from Section 10 and monotonicity in the cap. -/
namespace Cost.Machine
open Row

variable {α C : Type}

abbrev RowCost (α : Type) := Tree (α × Bool) → Nat → Prop
abbrev CostOnInput (α : Type) := Tree (α × Bool) → (Addr → Bool) → Nat → Prop

structure Width (H : RowCost α) : Prop where
  mono : ∀ T b c, Guard T → b ≤ c → H T b → H T c
  upper : ∀ T k, Guard T → 1 ≤ k → Mismatches T k → H T (3*(k+1)+1)
  exact_width : ∀ T n, Guard T → 1 ≤ n → Public T n → ∀ b, H T b ↔ n ≤ b

variable (M : System α C) (H : RowCost α)

/-- The extra guard is checked before invoking the row game.
At every threshold both costs accept an input failing this guard. -/
def Fixed : CostOnInput α := fun T restart b => Guarded T restart → H T b

def J : CostOnInput α := fun T restart b => Fixed H T restart b ∨ G M T restart b

def Bound (E : Inputs) (t : Nat) :=
  ∀ x j, E x j → HaltsBy M x j t

def Uniform (E : Inputs) (b : Nat) :=
  ∀ T restart, Domain M T restart E → Fixed H T restart b

def Dominated (E : Inputs) (F K : CostOnInput α) :=
  ∀ b, ∃ c, ∀ T restart, Domain M T restart E → K T restart b → F T restart c

def Equivalent (E : Inputs) (F K : CostOnInput α) :=
  Dominated M E F K ∧ Dominated M E K F

def singleton (x : Nat) : Inputs := fun y j => y = x ∧ j = 0

def fiber (x : Nat) : Inputs := fun y _ => y = x

variable {H M} {x j n b t : Nat} {E : Inputs}

theorem finite (length : ∀ T, Guard T → H T (T.len []))
    (T : Tree (α × Bool)) (restart : Addr → Bool) :
    Fixed H T restart (T.len []) ∧ J M H T restart (T.len []) := by
  have f : Fixed H T restart (T.len []) := fun g => length _ g.guard
  exact ⟨f,.inl f⟩

theorem Width.time_upper (w : Width H) (bound : Bound M E t) :
    Uniform M H E (3*(t+2)+1) := by
  intro T restart dom gd
  apply w.upper T (t+1) gd.guard (by omega)
  exact mismatches_time dom gd bound

theorem Width.time_witness (w : Width H) (hn : 1 ≤ n) (e : E x j) (run : Runs M x j n) :
    ∃ T restart, Regular T restart ∧ Domain M T restart E ∧ Guarded T restart ∧
      (∀ b, Fixed H T restart b ↔ n ≤ b) ∧ (∀ b, G M T restart b ↔ min j n ≤ b) := by
  obtain ⟨T,gd,dom,⟨pub⟩,reg,small⟩ := witness hn e run
  have exactCap := w.exact_width _ _ gd.guard hn pub
  refine ⟨T,_,reg,dom,gd,fun b => ?_,small⟩
  exact ⟨fun h => (exactCap b).mp (h gd),fun le _ => (exactCap b).mpr le⟩

theorem Width.time_lower (w : Width H) (bound : Uniform M H E b) : Bound M E b := by
  intro x j e
  apply (haltsBy_iff ..).mpr
  intro run
  obtain ⟨T,restart,_,dom,_,cost,_⟩ := w.time_witness (by omega : 1 ≤ b+1) e run
  exact Nat.not_succ_le_self b ((cost b).mp (bound T restart dom))

/-- The two inequalities for suprema expressed using only finite upper
bounds. Covers empty input relations and divergent computations. -/
theorem Width.time (w : Width H) (M : System α C) (E : Inputs) (t : Nat) :
    (Uniform M H E t → Bound M E t) ∧ (Bound M E t → Uniform M H E (3*(t+2)+1)) :=
  ⟨w.time_lower,w.time_upper⟩

theorem Width.bounded_iff (w : Width H) (M : System α C) (E : Inputs) :
    (∃ b, Uniform M H E b) ↔ ∃ t, Bound M E t :=
  ⟨fun ⟨b,h⟩ => ⟨b,w.time_lower h⟩,fun ⟨_,h⟩ => ⟨_,w.time_upper h⟩⟩

theorem Width.singleton_iff (w : Width H) (M : System α C) (x : Nat) :
    (∃ b, Uniform M H (singleton x) b) ↔ Halts M x 0 := by
  rw [w.bounded_iff]
  simp [Bound,singleton,Halts]

theorem finite_bound (all : ∀ j, Halts M x j) (b : Nat) :
    ∃ t, ∀ j ≤ b, HaltsBy M x j t := by
  induction b with
  | zero =>
    obtain ⟨t,h⟩ := all 0
    exact ⟨t,by simpa using h⟩
  | succ b ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,i,hi,stop⟩ := all (b+1)
    refine ⟨max t u,fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with lt|rfl
    · obtain ⟨s,hs,done⟩ := h j (by omega)
      exact ⟨s,by omega,done⟩
    · exact ⟨i,by omega,stop⟩

theorem Width.external_iff (w : Width H) (M : System α C) (x : Nat) :
    Dominated M (fiber x) (Fixed H) (G M) ↔ ∀ j, Halts M x j := by
  constructor
  · intro dom j
    obtain ⟨c,bound⟩ := dom j
    refine ⟨c,(haltsBy_iff ..).mpr (fun run => ?_)⟩
    obtain ⟨T,restart,_,good,_,cost,small⟩ := w.time_witness
      (by omega : 1 ≤ c+1) (show fiber x x j from rfl) run
    have := (cost c).mp (bound T restart good ((small j).mpr (by omega)))
    omega
  · intro all b
    obtain ⟨t,bound⟩ := finite_bound all b
    refine ⟨3*(max t b+2)+1,fun T restart dom small gd => ?_⟩
    apply w.upper T (max t b+1) gd.guard (by omega)
    exact mismatches_external dom gd small bound

/-- At each threshold the minimum is a disjunction. On inputs of
small G use domination, and on inputs of small H keep their cap. -/
theorem Width.minimum_iff (w : Width H) (M : System α C) (E : Inputs) :
    Dominated M E (Fixed H) (J M H) ↔ Dominated M E (Fixed H) (G M) := by
  constructor
  · intro dom b
    obtain ⟨c,cap⟩ := dom b
    exact ⟨c,fun T restart good small => cap T restart good (.inr small)⟩
  · intro dom b
    obtain ⟨c,cap⟩ := dom b
    refine ⟨max b c,fun T restart good small gd => ?_⟩
    rcases small with small|small
    · exact w.mono _ _ _ gd.guard (Nat.le_max_left ..) (small gd)
    · exact w.mono _ _ _ gd.guard (Nat.le_max_right ..) (cap T restart good small gd)

theorem Width.domination_iff (w : Width H) (M : System α C) (x : Nat) :
    Dominated M (fiber x) (Fixed H) (J M H) ↔ ∀ j, Halts M x j :=
  (w.minimum_iff ..).trans (w.external_iff ..)

theorem Width.equivalence_iff (w : Width H) (M : System α C) (x : Nat) :
    Equivalent M (fiber x) (Fixed H) (J M H) ↔ ∀ j, Halts M x j :=
  ⟨fun h => (w.domination_iff ..).mp h.1,fun all =>
    ⟨(w.domination_iff ..).mpr all,fun b => ⟨b,fun _ _ _ h => .inl h⟩⟩⟩

end Cost.Machine
