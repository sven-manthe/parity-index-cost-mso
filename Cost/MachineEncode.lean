import Cost.MachineSafety

/-! Running the deterministic binary tests on an encoded row tree.
The decoding function for the game and for the safety test is the same. -/
namespace Cost.Machine.Shape
open Row Row.Binary

variable {α : Type} (A : Scans α) (T : Tree (α × Bool)) (restart : Addr → Bool)

def expected : Node → Mode
  | .start => .start
  | .pad => .pad
  | .stop => .stop
  | .row r => .row (decide (r = []))
  | .cell r h => .cell (decide (h = 0)) (allFlags T r h)
  | .slot r h => .slot (decide (h = 0)) (allFlags T r h)
  | .mark r e => .mark e.yes (e.yes && allFlags T r e.slot)

def reachable : Node → Prop
  | .row r => Live T r
  | .cell r h => Live T r ∧ h ≤ T.len r
  | .slot r h => Live T r ∧ h < T.len r
  | .mark r e => Live T r ∧ Valid T r e
  | _ => True

def record : Node → Register A
  | .row r => initial A (decide (r = [])) false
  | .cell r h =>
    let w := zip (T.bot r) (T.top r)
    (false,restart r,(A true).scan w h,(A false).scan w h)
  | _ => initial A false false

theorem reached (u : Address) : reachable T (node T u) := by
  induction u using snoc_induction with
  | root => trivial
  | child u d ih =>
    rw [child_eq]
    generalize node T u = v at *
    cases v with
    | start => cases d; exact Live.root; trivial
    | pad | stop => cases d <;> trivial
    | row r => cases d; exact ⟨ih,Nat.zero_le _⟩; trivial
    | cell r h =>
      obtain ⟨live,_⟩ := ih
      by_cases inside : h < T.len r
      · cases d <;> simp [child,inside,reachable,live]
        exact inside
      · simp [child,inside,reachable]
    | slot r h =>
      obtain ⟨live,lt⟩ := ih
      cases d <;> cases h <;> simp [child,reachable,live,Valid,lt]
    | mark r e =>
      obtain ⟨live,valid⟩ := ih
      cases d with
      | true => trivial
      | false =>
        by_cases stop : T.stop r e
        · simp [child,stop,reachable]
        · simp only [child,stop,↓reduceIte]
          exact Live.next live valid stop

theorem expected_step (v : Node) (d : Bool) :
    advance (expected T v) (emit T restart v) d = expected T (child T v d) := by
  cases v with
  | cell r h =>
    by_cases inside : h < T.len r <;> cases d <;>
      simp [expected,emit,inside,child,advance,allFlags]
  | slot r h =>
    cases h <;> cases d <;> simp [expected,child,advance]
  | mark r e =>
    by_cases s : T.stop r e <;> cases d <;> simp [expected,child,emit,advance,s]
  | _ => cases d <;> rfl

theorem phase_encode (u : Address) :
    phase (encode T restart) u = expected T (node T u) := by
  induction u using snoc_induction with
  | root => rfl
  | child u d ih => rw [advance_phase,child_eq,ih]; exact expected_step ..

theorem record_step (v : Node) (d : Bool) :
    readRow A (record A T restart v) (emit T restart v) d = record A T restart (child T v d) := by
  cases v with
  | cell r h =>
    by_cases inside : h < T.len r <;> cases d <;>
      simp [record,emit,inside,child,readRow,Scanner.scan,zip]
  | slot r h => cases h <;> cases d <;> rfl
  | mark r e =>
    by_cases s : T.stop r e <;> cases d <;> simp [record,child,emit,readRow,s]
  | _ => cases d <;> rfl

theorem record_encode (u : Address) :
    (scans A).state (encode T restart) u = record A T restart (node T u) := by
  induction u using snoc_induction with
  | root => rfl
  | child u d ih => rw [Safety.state_child,child_eq,ih]; exact record_step ..

variable {A T restart} {r : Addr} {u : Address}

theorem cell_at (atU : node T u = .row r) (h : Nat) (le : h ≤ T.len r) :
    node T (along u h) = .cell r h := by
  induction h with
  | zero => simp [along_zero,child_eq,atU,child]
  | succ h ih =>
    rw [along_succ]
    exact cell_main (ih (by omega)) le

theorem live_at (live : Live T r) : ∃ u, node T u = .row r := by
  induction live with
  | root => exact ⟨[false],rfl⟩
  | @next r e _ valid ns ih =>
    obtain ⟨u,atU⟩ := ih
    have mark := via_slot (cell_slot (cell_at atU _ (Nat.le_of_lt valid.1)) valid.1) valid
    exact ⟨along u e.slot ++ [true] ++ [!e.yes] ++ [false],by rw [child_eq,mark]; simp [child,ns]⟩

theorem encode_chains (T : Tree (α × Bool)) (restart : Addr → Bool) :
    Chains (encode T restart) := by
  intro u b row
  unfold encode at row
  cases atU : node T u with
  | row r =>
    refine ⟨T.len r,?_⟩
    rw [encode,cell_at atU _ (Nat.le_refl _)]
    simp [emit]
  | cell r h =>
    rw [atU,emit] at row
    split at row <;> contradiction
  | _ => rw [atU] at row; contradiction

theorem encode_shape (loc : Local T) (restart : Addr → Bool) :
    structural.Accepts (encode T restart) := by
  intro u
  change good (phase _ u) _ = true
  rw [phase_encode,encode]
  have ok := reached T u
  generalize node T u = v at *
  cases v with
  | cell r h =>
    have pos := loc.pos _ ok.1
    by_cases inside : h < T.len r
    · simp [expected,emit,inside,good]
    · simp [expected,emit,inside,good,show h ≠ 0 by omega]
  | mark r e =>
    obtain ⟨live,valid⟩ := ok
    simp only [expected,emit,good,decide_eq_true_eq]
    exact ⟨trivial,trivial,fun stop => (unit_iff ..).mpr (loc.stop r e live valid stop)⟩
  | slot => simp [expected,emit,good]
  | _ => rfl

theorem encode_scans (A : Scans α) (T : Tree (α × Bool)) (restart : Addr → Bool) :
    (scans A).Accepts (encode T restart) ↔ Reads A T restart := by
  have check (u : Address) :
      (scans A).check ((scans A).state (encode T restart) u) (encode T restart u) =
      endCheck A (record A T restart (node T u)) (emit T restart (node T u)) := by
    rw [record_encode]
    rfl
  have ends (r : Addr) :
      endCheck A (record A T restart (.cell r (T.len r)))
        (emit T restart (.cell r (T.len r))) = true ↔
      (A (restart r)).Accepts (zip (T.bot r) (T.top r)) (T.len r) := by
    simp only [record,emit,Nat.lt_irrefl,↓reduceIte,endCheck]
    let w := zip (T.bot r) (T.top r)
    have h (b : Bool) :
        (if b then (A true).final ((A true).scan w (T.len r)) else
          (A false).final ((A false).scan w (T.len r))) = true ↔
        (A b).Accepts w (T.len r) := by cases b <;> rfl
    exact h (restart r)
  constructor
  · intro test
    refine ⟨?_,fun r live => ?_⟩
    · have h := test [false]
      rw [check] at h
      exact h
    · obtain ⟨u,atU⟩ := live_at live
      have h := test (along u (T.len r))
      rw [check,cell_at atU _ (Nat.le_refl _)] at h
      exact (ends r).mp h
  · rintro ⟨root,read⟩ u
    rw [check]
    have ok := reached T u
    generalize node T u = v at *
    cases v with
    | row r =>
      cases r with
      | nil => exact root
      | cons => rfl
    | cell r h =>
      obtain ⟨live,le⟩ := ok
      rcases Nat.lt_or_eq_of_le le with lt|rfl
      · simp [emit,lt,endCheck]
      · exact (ends r).mpr (read r live)
    | _ => rfl

theorem encode_safety (A : Scans α) (loc : Local T) (restart : Addr → Bool) :
    (safety A).Accepts (encode T restart) ↔ Reads A T restart := by
  rw [safety,Safety.both_iff,encode_scans]
  exact ⟨And.right,fun read => ⟨encode_shape loc _,read⟩⟩

end Cost.Machine.Shape
