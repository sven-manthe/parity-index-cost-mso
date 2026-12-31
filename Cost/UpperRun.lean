import Cost.UpperExtract

namespace Cost.Upper
open Row Index.Round
variable {α : Type} {T : Tree α} {m : Nat}
variable {A : ∀ r, Live T r → Nonempty (Plan T m r)}
variable {s : Nat → State A} {o : Nat → Op}

/-- The actual row entries and exits in an infinite sequence of links.
All moves between a row entry and its final digit are reset-free. -/
structure Run (s : Nat → State A) (o : Nat → Op) where
  cut : Nat → Cut s
  round : ∀ i, RoundPassage (o := o) (cut i)
  next : ∀ i, cut (i+1) = (round i).target

noncomputable def Run.extract (links : ∀ i, Link A (s i) (o i) (s (i+1))) : Run s o := by
  let round (c : Cut s) : RoundPassage (o := o) c :=
    Classical.choice (round_exists links c)
  let cut : Nat → Cut s := Nat.rec (Classical.choice (cut_exists links 0))
    (fun _ c => (round c).target)
  exact ⟨cut,fun i => round (cut i),fun _ => rfl⟩

namespace Run
variable (R : Run s o)

abbrev time (i : Nat) := (R.cut i).time
abbrev row (i : Nat) := (R.cut i).addr
abbrev name (i : Nat) := (R.cut i).name
abbrev control (i : Nat) := (s (R.time i)).control
abbrev column (i : Nat) := (R.round i).column
abbrev chosen (i : Nat) := (R.round i).chosen
abbrev pass (i : Nat) := (R.round i).pass
abbrev mark (i : Nat) := (R.pass i).mark
abbrev index (i : Nat) := (R.pass i).index
abbrev side (i : Nat) := (R.pass i).side
abbrev last (i : Nat) := (R.pass i).last
abbrev action (i : Nat) := o (R.last i)

theorem time_next (i : Nat) : R.time (i+1) = R.last i+1 := by exact congrArg Cut.time (R.next i)

theorem row_next (i : Nat) : R.row (i+1) = R.row i ++ [R.mark i] := by exact congrArg Cut.addr (R.next i)

theorem name_next (i : Nat) : R.name (i+1) = nameOf ((s (R.last i+1)).loc) := by
  exact congrArg Cut.name (R.next i)

theorem time_lt (i : Nat) : R.time i < R.time (i+1) := by
  rw [R.time_next]
  exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_of_le (R.pass i).later)

theorem time_mono {i j : Nat} (h : i ≤ j) : R.time i ≤ R.time j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (R.time_lt _))

theorem time_large (i : Nat) : i ≤ R.time i := by
  induction i with
  | zero => omega
  | succ i ih => have := R.time_lt i; omega

theorem live (i : Nat) : Live T (R.row i) := State.row_live (R.cut i).atRow
theorem test (i : Nat) : decoration A (R.row i) = .test (R.column i) (R.chosen i) :=
  (R.round i).test

theorem exit (i : Nat) : ExitAt T (decoration A) m (R.row i) (R.column i) (R.chosen i)
    (s (R.last i)).loc (R.control i) (R.action i)
    (s (R.time (i+1))).loc (R.control (i+1)) (R.mark i) (R.index i) (R.side i) := by
  have eq := (R.pass i).control.trans (R.round i).entryControl
  have data := (R.pass i).exit
  rw [eq] at data
  change ExitAt T (decoration A) m _ _ _ _ _ _ (s (R.time (i+1))).loc
    (s (R.time (i+1))).control _ _ _
  rw [R.time_next]
  exact data

theorem side_bound (i : Nat) (side : R.side i = true) : R.index i < R.column i+2 := by
  have e := R.exit i
  rw [side] at e
  exact e.sideBound

theorem main_bound (i : Nat) (main : R.side i = false) : R.column i+2 ≤ R.index i := by
  have e := R.exit i
  rw [main] at e
  exact e.mainBound

theorem main_mark (i : Nat) (main : R.side i = false) : R.mark i = R.chosen i := by
  have e := R.exit i
  rw [main] at e
  exact e.mainMark

theorem main_plan (i : Nat) (main : R.side i = false) :
    ∃ h : (assign A (R.row i) (R.live i)).choice =
        .test (assign A (R.row i) (R.live i)).column (R.mark i),
      (assign A (R.row (i+1)) (R.live (i+1))).column =
        ((assign A (R.row i) (R.live i)).tail h).column ∧
      (assign A (R.row (i+1)) (R.live (i+1))).row =
        ((assign A (R.row i) (R.live i)).tail h).row ∧
      (assign A (R.row (i+1)) (R.live (i+1))).edge =
        ((assign A (R.row i) (R.live i)).tail h).edge ∧
      (assign A (R.row (i+1)) (R.live (i+1))).finish =
        ((assign A (R.row i) (R.live i)).tail h).finish := by
  have ht := R.test i
  rw [← R.main_mark i main] at ht
  obtain ⟨hn,h,eq⟩ := main_assignment A (R.live i) ht
  have helper (r : Addr) (live : Live T r) (same : r = R.row i ++ [R.mark i]) :
      (assign A r live).column = ((assign A (R.row i) (R.live i)).tail h).column ∧
      (assign A r live).row = ((assign A (R.row i) (R.live i)).tail h).row ∧
      (assign A r live).edge = ((assign A (R.row i) (R.live i)).tail h).edge ∧
      (assign A r live).finish = ((assign A (R.row i) (R.live i)).tail h).finish := by
    subst r
    exact ⟨congrArg Plan.column eq,congrArg Plan.row eq,congrArg Plan.edge eq,congrArg Plan.finish eq⟩
  exact ⟨h,helper _ _ (R.row_next i)⟩

theorem side_least (i : Nat) (side : R.side i = true) :
    assign A (R.row (i+1)) (R.live (i+1)) = leastPlan A _ (R.live (i+1)) := by
  have e := R.exit i
  rw [side] at e
  have le := e.sideSlot
  have markEq : R.mark i = ⟨(R.mark i).yes,(R.mark i).slot⟩ := by cases R.mark i; rfl
  have target : R.row (i+1) = R.row i ++ [⟨(R.mark i).yes,(R.mark i).slot⟩] :=
    (R.row_next i).trans (congrArg (fun e => R.row i ++ [e]) markEq)
  have helper (r : Addr) (hr : Live T r)
      (same : r = R.row i ++ [⟨(R.mark i).yes,(R.mark i).slot⟩]) :
      assign A r hr = leastPlan A r hr := by
    subst r
    exact side_assignment A (R.live i) (R.test i) le hr
  exact helper _ _ target

theorem mode_bound (i : Nat) : R.column i+2 ≤ m := by
  have h := (assign A (R.row i) (R.live i)).col_bound
  rwa [test_column A (R.live i) (R.test i)] at h

theorem main_column (i : Nat) (main : R.side i = false) : R.column (i+1) = R.column i := by
  obtain ⟨h,eq,_,_,_⟩ := R.main_plan i main
  rw [test_column A (R.live (i+1)) (R.test (i+1))] at eq
  exact eq.trans (test_column A (R.live i) (R.test i))

theorem reset_control (i : Nat) (reset : R.action i = .reset) : R.control (i+1) = m := by
  have e := R.exit i
  rw [reset] at e
  exact e.reset_control

theorem main_reset_name (i : Nat) (main : R.side i = false) (reset : R.action i = .reset) :
    R.name (i+1) = true := by
  have e := R.exit i
  rw [main,reset] at e
  have hn := e.main_reset_name
  rw [(R.cut (i+1)).atRow] at hn
  exact hn

theorem main_stays_c (i : Nat) (main : R.side i = false)
    (full : R.control i = m) (name : R.name i = true) :
    ¬ Exc T (decoration A) (R.row i) (R.column i) (R.chosen i) ∧
      R.control (i+1) = m ∧ R.name (i+1) = true := by
  have atExit := (R.pass i).keepsC ((R.round i).entryControl.trans full)
      ((R.round i).entryName.trans name)
  have e := R.exit i
  rw [main] at e
  have eq := (R.pass i).control.trans (R.round i).entryControl
  obtain ⟨ordinary,ctrl,c⟩ := e.staysC (R.mode_bound i) full atExit (fun r h a f loc => by
    change f = decide ((s (R.cut i).time).control < h)
    rw [← eq]
    exact (State.digit_data loc).2)
  rw [(R.cut (i+1)).atRow] at c
  exact ⟨ordinary,ctrl,c⟩

theorem lower_after (i : Nat) {d : Nat} (dm : d ≤ m) (bound : d ≤ R.control i)
    (yes : (R.mark i).yes = true → d < R.index i) : d ≤ R.control (i+1) :=
  (R.exit i).lowerControl dm bound yes

theorem no_requires_small (i : Nat) (side : R.side i = true) (no : (R.mark i).yes = false) :
    R.control i < R.index i := by
  have eq := (R.pass i).control.trans (R.round i).entryControl
  have e := R.exit i
  rw [side] at e
  exact e.no_requires_small no (fun r h a f loc => by
    change f = decide ((s (R.cut i).time).control < h)
    rw [← eq]
    exact (State.digit_data loc).2)

theorem eventually_actions (h : Eventually (fun i => R.action i ≠ .reset)) :
    Eventually (fun i => o i ≠ .reset) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨R.time n,fun j hj => ?_⟩
  obtain ⟨i,hi,first⟩ := least_nat (p := fun i => j < R.time i)
    ⟨j+1,by have := R.time_large (j+1); omega⟩
  have ni : n < i := by
    exact Nat.lt_of_not_ge (fun hin => Nat.not_lt_of_ge
      (Nat.le_trans (R.time_mono hin) hj) hi)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have qj : R.time q ≤ j := Nat.le_of_not_gt (fun b => by have := first q b; omega)
  rw [R.time_next] at hi
  by_cases atEntry : j = R.time q
  · rw [atEntry,(R.round q).entrySkip]
    decide
  · by_cases atExit : j = R.last q
    · rw [atExit]
      exact hn q (by omega)
    · have hq : R.time q + 1 ≤ j := by omega
      have hl : j < R.last q := by omega
      exact (R.pass q).quiet j hq hl

end Run
end Cost.Upper
