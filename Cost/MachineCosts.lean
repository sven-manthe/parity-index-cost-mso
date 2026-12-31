import Cost.MachineAgreement

/-! Costs defined on all full binary trees, with value zero off the
fixed guard. The two comparisons use the same restart counter even
on inputs that fail the safety tests. -/
namespace Cost.Machine.Shape
open Row Row.Binary

variable {α C : Type}
abbrev RawCost (α : Type) := Full α → Nat → Prop

def FixedCost : RawCost α := fun t b =>
  RawGuard t → ∃ (T : Tree (α × Bool)) (a : Addr → Bool), t = encode T a ∧ H T b

variable {T : Tree (α × Bool)} {a : Addr → Bool} {b : Nat}

theorem fixed_iff (T : Tree (α × Bool)) (a : Addr → Bool) (b : Nat) :
    FixedCost (encode T a) b ↔ Fixed H T a b := by
  constructor
  · intro win guard
    obtain ⟨U,c,eq,h⟩ := win ((raw_guard ..).mpr guard)
    have gd := (raw_guard U c).mp (eq ▸ (raw_guard T a).mpr guard)
    exact Same.win ⟨c,a,eq.symm⟩ gd.guard h
  · exact fun h g => ⟨T,a,rfl,h ((raw_guard ..).mp g)⟩

theorem finish_iff {r : Addr} {u : Address} (atU : node T u = .row r) (L : Nat) :
    encode T a (along u L) = .finish ↔ L = T.len r := by
  rcases Nat.lt_trichotomy L (T.len r) with lt|eq|gt
  · simp [encode,cell_at atU _ (Nat.le_of_lt lt),emit,lt,Nat.ne_of_lt lt]
  · subst L
    simp [encode,cell_at atU _ (Nat.le_refl _),emit]
  · simp [encode,overrun atU gt,emit,Nat.ne_of_gt gt]

variable [Inhabited α] (M : System α C)

/-- Read the second tape directly on the top of each restart chain. -/
def Counter : RawCost α := fun t b => RawGuard t →
  ∀ u, t u = .row true → ∀ L, t (along u L) = .finish →
    count M (fun h => (t (along u h)).data.2) L ≤ b

def Minimum : RawCost α := fun t b => FixedCost t b ∨ Counter M t b

theorem count_encoded {r : Addr} {u : Address} (atU : node T u = .row r)
    (L : Nat) (le : L ≤ T.len r) :
    count M (fun h => (encode T a (along u h)).data.2) L = count M (T.top r) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [count,count,ih (by omega)]
    have lt : L < T.len r := le
    simp [data,encode,cell_at atU _ (Nat.le_of_lt lt),emit,lt,Symbol.data]

theorem counter_iff (T : Tree (α × Bool)) (a : Addr → Bool) (b : Nat) :
    Counter M (encode T a) b ↔ G M T a b := by
  constructor
  · intro small gd r live res
    have atU := address_row live
    have lim := small ((raw_guard ..).mpr gd) (rowAt r)
      (by simp [encode,atU,emit,res]) (T.len r) ((finish_iff atU _).mpr rfl)
    rw [count_encoded M atU _ (Nat.le_refl _)] at lim
    exact lim
  · intro small g u row L stop
    obtain ⟨r,atU⟩ := row_of_encoded ⟨true,row⟩
    have live := reached T u
    rw [atU] at live
    have restart : a r = true := by simpa [encode,atU,emit] using row
    rw [(finish_iff atU L).mp stop,count_encoded M atU _ (Nat.le_refl _)]
    exact small ((raw_guard ..).mp g) r live restart

theorem minimum_iff (T : Tree (α × Bool)) (a : Addr → Bool) (b : Nat) :
    Minimum M (encode T a) b ↔ J M H T a b :=
  or_congr (fixed_iff ..) (counter_iff ..)

theorem finite (t : Full α) : ∃ b, FixedCost t b ∧ Minimum M t b := by
  suffices h : ∃ b, FixedCost t b by
    obtain ⟨b,w⟩ := h
    exact ⟨b,w,.inl w⟩
  by_cases gd : RawGuard t
  · obtain ⟨U,c,_,rfl⟩ := (structural_iff t).mp ⟨gd.1,gd.2.1⟩
    exact ⟨U.len [],fun _ => ⟨U,c,rfl,H.finite U⟩⟩
  · exact ⟨0,fun h => False.elim (gd h)⟩

variable (A : Scans α) (E : Inputs)

def Recognizes :=
  ∀ T restart, Reads A T restart ↔ Domain M T restart E

omit [Inhabited α] in
theorem encoded_domain (test : Recognizes M A E) (gd : Guarded T a) :
    (safety A).Accepts (encode T a) ↔ Domain M T a E :=
  (encode_safety A ⟨gd.guard.pos,gd.guard.stop⟩ a).trans (test T a)

theorem uniform_iff (test : Recognizes M A E) (b : Nat) :
    (∀ t, (safety A).Accepts t → FixedCost t b) ↔ Uniform M H E b := by
  constructor
  · intro bound T a dom gd
    have safe := (encoded_domain M A E test gd).mpr dom
    exact (fixed_iff ..).mp (bound _ safe) gd
  · intro bound t safe g
    obtain ⟨T,a,gd,read,rfl⟩ := (inputs A t).mp ⟨safe,g⟩
    exact ⟨T,a,rfl,bound T a ((test T a).mp read) gd⟩

structure Represents (F : RawCost α) (K : CostOnInput α) : Prop where
  off : ∀ t b, ¬ RawGuard t → F t b
  encoded : ∀ T a b, F (encode T a) b ↔ K T a b

def Comparison (F K : RawCost α) :=
  ∀ b, ∃ c, ∀ t, (safety A).Accepts t → K t b → F t c

def Mutual (F K : RawCost α) :=
  Comparison A F K ∧ Comparison A K F

theorem comparison_iff (test : Recognizes M A E)
    {F K : RawCost α} {F' K' : CostOnInput α}
    (l : Represents F F') (r : Represents K K') (off : ∀ T a b, ¬ Guarded T a → F' T a b) :
    Comparison A F K ↔ Dominated M E F' K' := by
  constructor
  · intro dom b
    obtain ⟨c,small⟩ := dom b
    refine ⟨c,fun T a valid k => ?_⟩
    by_cases gd : Guarded T a
    · have safe := (encoded_domain M A E test gd).mpr valid
      exact (l.encoded ..).mp (small _ safe ((r.encoded ..).mpr k))
    · exact off T a c gd
  · intro dom b
    obtain ⟨c,small⟩ := dom b
    refine ⟨c,fun t valid k => ?_⟩
    by_cases gd : RawGuard t
    · obtain ⟨T,a,_,read,rfl⟩ := (inputs A t).mp ⟨valid,gd⟩
      exact (l.encoded ..).mpr (small T a ((test T a).mp read) ((r.encoded ..).mp k))
    · exact l.off t c gd

omit [Inhabited α] in
theorem represents_fixed : Represents (α := α) FixedCost (Fixed H) :=
  ⟨fun _ _ ng g => False.elim (ng g),fixed_iff⟩

theorem represents_min : Represents (Minimum M) (J M H) :=
  ⟨fun t b ng => .inl (represents_fixed.off t b ng),minimum_iff M⟩

theorem external (test : Recognizes M A E) :
    (Comparison A FixedCost (Minimum M) ↔ Dominated M E (Fixed H) (J M H)) ∧
    (Mutual A FixedCost (Minimum M) ↔ Equivalent M E (Fixed H) (J M H)) := by
  have cmp := comparison_iff M A E test represents_fixed (represents_min M)
    (fun _ _ _ ng g => False.elim (ng g))
  have rev := comparison_iff M A E test (represents_min M) represents_fixed
    (fun _ _ _ ng => .inl (fun g => False.elim (ng g)))
  exact ⟨cmp,and_congr cmp rev⟩

end Cost.Machine.Shape
