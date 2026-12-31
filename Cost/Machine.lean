import Cost.Row

/-! Section 11. The machine is observed through columns of an infinite word.
A transition test can lose the last known column. Vertical comparisons use
the entire letter, including the clock bit. -/
namespace Cost.Machine
open Row Index.Round

variable {α C : Type}

/-- The test sees the two length-L prefixes. The two track predicates
read the initial inputs on their respective nonnegative half tapes. -/
structure System (α C : Type) where
  init : Nat → Nat → C
  step : C → C
  col : C → Nat → α
  active : α → Bool
  first : α → Bool
  second : α → Bool
  init_first : ∀ x j h, first (col (init x j) h) = decide (h < x)
  init_second : ∀ x j h, second (col (init x j) h) = decide (h < j)
  test : Nat → (Nat → α) → (Nat → α) → Prop
  passes : ∀ c L, active (col c 0) = true → 1 ≤ L → test L (col c) (col (step c))
  shrink : ∀ L u v c r, test L u v → active (col c 0) = true →
    1 ≤ r → r ≤ L → (∀ h < r, u h = col c h) → ∀ h, h + 1 < r → v h = col (step c) h

variable (M : System α C)

def System.run (x j : Nat) : Nat → C
  | 0 => M.init x j
  | s+1 => M.step (System.run x j s)

/-- Runs for at least n steps, possibly forever. -/
def Runs (x j n : Nat) :=
  ∀ s < n, M.active (M.col (M.run x j s) 0) = true

def HaltsBy (x j t : Nat) :=
  ∃ s ≤ t, M.active (M.col (M.run x j s) 0) = false

def Halts (x j : Nat) := ∃ t, HaltsBy M x j t

theorem haltsBy_iff (x j t : Nat) : HaltsBy M x j t ↔ ¬ Runs M x j (t+1) := by
  simp [HaltsBy,Runs,Nat.lt_succ_iff]

abbrev Inputs := Nat → Nat → Prop
abbrev Track (α : Type) := Nat → α × Bool

def data (u : Track α) (h : Nat) := (u h).1

def Marker (L : Nat) (u : Track α) (m : Nat) :=
  m < L ∧ ∀ h < L, (u h).2 = decide (h = m)

def Initial (x j L : Nat) (v : Track α) :=
  ∀ h < L, data v h = M.col (M.init x j) h

/-- All constraints other than the guard are local to one row, apart
from requiring a restart at the root. A restart can expose proper
prefixes of either or both unary inputs. -/
structure Good (E : Inputs) (L : Nat) (u v : Track α) (reset : Bool) : Prop where
  active : M.active (data u 0) = true
  restart : reset = true →
    Marker L u (L-1) ∧ Marker L v 0 ∧ ∃ x j, E x j ∧ Initial M x j L v
  ordinary : reset = false →
    (∃ h, Marker L u h ∧ Marker L v (h+1)) ∧ M.test L (data u) (data v)

variable (T : Tree (α × Bool)) (restart : Addr → Bool)

structure Domain (E : Inputs) : Prop where
  root : restart [] = true
  rows : ∀ r, Live T r → Good M E (T.len r) (T.bot r) (T.top r) (restart r)

/-- Infinite routes may start at any live round, including after a
nonempty prefix. The extra clause is recurrence of restarts. -/
structure Guarded : Prop where
  guard : Guard T
  recurrent : ∀ (r : Nat → Addr) (e : Nat → Mark),
    (∀ i, Live T (r i)) → (∀ i, Valid T (r i) (e i)) →
    (∀ i, r (i+1) = r i ++ [e i]) → Often (fun i => restart (r i) = true)

/-- The count is defined also on rows failing the machine tests. -/
def count (v : Track α) : Nat → Nat
  | 0 => 0
  | h+1 => count v h + (M.second (data v h)).toNat

def G (b : Nat) :=
  Guarded T restart →
  ∀ r, Live T r → restart r = true → count M (T.top r) (T.len r) ≤ b

variable {M T restart} {E : Inputs} {L x j n k t : Nat} {u v : Track α}

theorem Initial.count_eq (init : Initial M x j L v) :
    count M v L = min j L := by
  induction L with
  | zero => simp [count]
  | succ h ih =>
    rw [count, ih (fun i hi => init i (by omega)), init h (by omega), M.init_second]
    by_cases hj : h < j
    · simp [hj]; omega
    · simp [hj]; omega

theorem Marker.at_pos {m : Nat} (a : Marker L u m) :
    (u m).2 = true := by simp [a.2 m a.1]

theorem Marker.unique {m h : Nat} (a : Marker L u m) (lt : h < L)
    (flag : (u h).2 = true) : h = m := by
  simpa [a.2 h lt] using flag

/-- A bottom whose marker is visible and not last must give an ordinary
step. The shrinking prefix and the advancing clock are independent. -/
theorem Good.advance {b : Bool} {c : C} {r s : Nat} (ok : Good M E L u v b)
    (rpos : 1 ≤ r) (rl : r ≤ L) (sl : s+1 < L) (flag : (u s).2 = true)
    (same : ∀ h < r, data u h = M.col c h) :
    M.active (M.col c 0) = true ∧ (v (s+1)).2 = true ∧
      ∀ h, h+1 < r → data v h = M.col (M.step c) h := by
  have act := ok.active
  rw [same 0 rpos] at act
  have normal : b = false := by
    cases b with
    | false => rfl
    | true =>
      have := (ok.restart rfl).1.unique (by omega : s < L) flag
      omega
  obtain ⟨⟨d,a,f⟩,test⟩ := ok.ordinary normal
  have eq := a.unique (by omega : s < L) flag
  subst d
  exact ⟨act,f.at_pos,M.shrink L _ _ c r test act rpos rl same⟩

/-- Matching in the first k columns, starting at a restart with known
completion (x,j), implies survival for k steps. At stage k-1 only
column zero is still known. -/
theorem runs_of_matching (dom : Domain M T restart E)
    (r : Nat → Addr) (live : ∀ i, Live T (r i)) (long : ∀ i, k+1 < T.len (r i))
    (start : Nat) (res : restart (r start) = true)
    (init : Initial M x j (T.len (r start)) (T.top (r start)))
    (agree : ∀ i ≥ start, ∀ h < k, T.top (r i) h = T.bot (r (i+1)) h) :
    Runs M x j k := by
  have invariant (s : Nat) (sk : s < k) :
      (T.bot (r (start+1+s)) s).2 = true ∧
      ∀ h < k-s, data (T.bot (r (start+1+s))) h = M.col (M.run x j s) h := by
    induction s with
    | zero =>
      have clock := ((dom.rows _ (live start)).restart res).2.1
      have ll := long start
      refine ⟨?_,fun h hk => ?_⟩
      · rw [Nat.add_zero,← agree start (Nat.le_refl _) 0 sk]
        exact clock.at_pos
      · rw [Nat.add_zero, data, ← agree start (Nat.le_refl _) h hk]
        exact init h (by omega)
    | succ s ih =>
      obtain ⟨clock,prefixEq⟩ := ih (by omega)
      have ll := long (start+1+s)
      have move := (dom.rows _ (live (start+1+s))).advance
        (by omega : 1 ≤ k-s) (by omega) (by omega : s+1 < T.len (r (start+1+s))) clock prefixEq
      refine ⟨?_,fun h hk => ?_⟩
      · rw [← Nat.add_assoc (start+1) s 1, ← agree (start+1+s) (by omega) (s+1) sk]
        exact move.2.1
      · rw [← Nat.add_assoc (start+1) s 1, data, ← agree (start+1+s) (by omega) h (by omega)]
        exact move.2.2 h (by omega)
  intro s sk
  rw [← (invariant s sk).2 0 (by omega)]
  exact (dom.rows _ (live (start+1+s))).active

/-- The upper argument only needs bounded running times for completions
of long restart rows. Smaller rows may use arbitrary inputs. -/
theorem mismatches (dom : Domain M T restart E) (g : Guarded T restart)
    (bound : ∀ a, Live T a → k+1 < T.len a → restart a = true →
      ∀ x j, E x j → Initial M x j (T.len a) (T.top a) → ¬ Runs M x j k) :
    Mismatches T k := by
  intro r live long path
  have valid (i : Nat) : Valid T (r i) ⟨false,T.len (r i)-1⟩ := by
    have := long i
    exact ⟨by dsimp; omega,fun _ => by dsimp; omega⟩
  apply Classical.byContradiction
  intro rare
  obtain ⟨cut,tail⟩ := not_often rare
  obtain ⟨start,late,res⟩ := g.recurrent r _ live valid path cut
  obtain ⟨x,j,e,init⟩ := ((dom.rows _ (live start)).restart res).2.2
  apply bound _ (live start) (long start) res x j e init
  apply runs_of_matching dom r live long start res init
  intro i hi h hk
  exact Classical.byContradiction fun ne => tail i (by omega) ⟨h,hk,ne⟩

theorem mismatches_time (dom : Domain M T restart E) (g : Guarded T restart)
    (bound : ∀ x j, E x j → HaltsBy M x j t) :
    Mismatches T (t+1) :=
  mismatches dom g fun _ _ _ _ x j e _ => (haltsBy_iff ..).mp (bound x j e)

theorem mismatches_external {b x : Nat} (dom : Domain M T restart (fun y _ => y = x))
    (g : Guarded T restart) (small : G M T restart b)
    (bound : ∀ j ≤ b, HaltsBy M x j t) :
    Mismatches T (max t b + 1) := by
  apply mismatches dom g
  rintro a live long res _ j rfl init run
  have seen := small g a live res
  rw [init.count_eq] at seen
  exact (haltsBy_iff ..).mp (bound j (by omega)) (fun s hs => run s (by omega))

end Cost.Machine
