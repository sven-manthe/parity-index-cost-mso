import Cost.UpperRun

namespace Cost.Upper
open Row Index.Round
variable {α : Type} {T : Tree α} {m : Nat}
variable {A : ∀ r, Live T r → Nonempty (Plan T m r)}
variable {s : Nat → State A} {o : Nat → Op}

namespace Run
variable (R : Run s o)

noncomputable abbrev plan (i : Nat) : Plan T m (R.row i) := assign A _ (R.live i)

theorem plan_choice (i : Nat) : (R.plan i).choice = .test (R.column i) (R.chosen i) :=
  (decoration_at A (R.live i)).symm.trans (R.test i)

theorem plan_column (i : Nat) : (R.plan i).column = R.column i :=
  ((R.plan i).test_data (R.plan_choice i)).1

theorem plan_edge (i : Nat) (main : R.side i = false) : (R.plan i).edge 0 = R.mark i :=
  ((R.plan i).test_data (R.plan_choice i)).2.1.trans (R.main_mark i main).symm

theorem main_trajectory (i : Nat) (main : ∀ j ≥ i, R.side j = false) (n : Nat) :
    (R.plan (i+n)).column = (R.plan i).column ∧
    (∀ j, (R.plan (i+n)).row j = (R.plan i).row (n+j)) ∧
    (∀ j, (R.plan (i+n)).edge j = (R.plan i).edge (n+j)) ∧
    (R.plan (i+n)).finish = (R.plan i).finish.map (· - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h,col,row,edge,fin⟩ := R.main_plan (i+n) (main (i+n) (by omega))
    change (R.plan (i+n+1)).column = _ ∧ _ ∧ _ ∧ _
    refine ⟨col.trans ih.1,fun j => ?_,fun j => ?_,?_⟩
    · have hrow := congrFun row j
      change (R.plan (i+n+1)).row j = (R.plan (i+n)).row (j+1) at hrow
      exact hrow.trans ((ih.2.1 (j+1)).trans (congrArg (R.plan i).row (by omega)))
    · have hedge := congrFun edge j
      change (R.plan (i+n+1)).edge j = (R.plan (i+n)).edge (j+1) at hedge
      exact hedge.trans ((ih.2.2.1 (j+1)).trans (congrArg (R.plan i).edge (by omega)))
    · change (R.plan (i+n+1)).finish = (R.plan (i+n)).finish.map (· - 1) at fin
      change (R.plan (i+n+1)).finish = _
      rw [fin,ih.2.2.2,Option.map_map]
      congr

theorem main_exceptions (i : Nat) (main : ∀ j ≥ i, R.side j = false) :
    Often (fun j => Exc T (decoration A) (R.row j) (R.column j) (R.chosen j)) := by
  let P := R.plan i
  have inf : P.finish = none := by
    cases finish : P.finish with
    | none => rfl
    | some n =>
      have hn := (R.main_trajectory i main n).2.2.2
      change (R.plan (i+n)).finish = P.finish.map (· - n) at hn
      simp [finish] at hn
      have impossible := R.plan_choice (i+n)
      simp [Plan.choice,hn] at impossible
  have events : Often (fun n =>
      ((P.edge n).yes = true ∧ Effective T (P.row n) (P.edge n) (P.column+2)) ∨
      T.top (P.row n) P.column ≠ T.bot (P.row (n+1)) P.column) := by
    rcases P.outcome with ⟨n,hn,_,_⟩ | ⟨_,h⟩
    · simp [inf] at hn
    · exact h
  have row (n) : P.row n = R.row (i+n) := by
    have left := (R.main_trajectory i main n).2.1 0
    simpa only [Nat.add_zero,(R.plan (i+n)).start] using left.symm
  have mark (n) : P.edge n = R.chosen (i+n) := by
    have atMain := main (i+n) (by omega)
    have left := (R.main_trajectory i main n).2.2.1 0
    have step := R.plan_edge (i+n) atMain
    exact (by simpa only [Nat.add_zero] using left.symm.trans (step.trans (R.main_mark _ atMain)))
  have col (n) : P.column = R.column (i+n) :=
    (R.main_trajectory i main n).1.symm.trans (R.plan_column _)
  intro k
  obtain ⟨n,hn,h | h⟩ := events k
  · have c := col n
    exact ⟨i+n,by omega,.inr (by simpa only [row,mark,c] using h)⟩
  · refine ⟨i+n+1,by omega,.inl ⟨R.row (i+n),R.column (i+n),R.chosen (i+n),?_,R.test _,?_⟩⟩
    · exact (R.row_next (i+n)).trans
        (congrArg (fun e => R.row (i+n) ++ [e]) (R.main_mark _ (main _ (by omega))))
    · have first : R.column (i+n) = P.column := (col n).symm
      have next : R.column (i+n+1) = P.column := by simpa [Nat.add_assoc] using (col (n+1)).symm
      rw [first,next]
      simpa only [row,Nat.add_assoc] using h

theorem quiet_main_tail (i : Nat) (main : ∀ j ≥ i, R.side j = false) :
    Eventually (fun j => R.action j ≠ .reset) := by
  refine ⟨i,fun j hj reset => ?_⟩
  have full : ∀ n ≥ j+1, R.control n = m ∧ R.name n = true := by
    intro n hn
    induction hn with
    | refl => exact ⟨R.reset_control j reset,R.main_reset_name j (main j hj) reset⟩
    | @step n hn ih =>
      have base : j+1 ≤ n := hn
      exact (R.main_stays_c n (main n (by omega)) ih.1 ih.2).2
  obtain ⟨n,hn,exc⟩ := R.main_exceptions i main (j+1)
  have f := full n hn
  exact (R.main_stays_c n (main n (by omega)) f.1 f.2).1 exc

theorem first_side (often : Often (fun j => R.side j = true)) (n : Nat) :
    ∃ j ≥ n, R.side j = true ∧ ∀ i, n ≤ i → i < j → R.side i = false := by
  obtain ⟨j,⟨hj,side⟩,minimal⟩ := least_nat (often n)
  refine ⟨j,hj,side,fun i hi lt => ?_⟩
  cases b : R.side i
  · rfl
  · have := minimal i ⟨hi,b⟩
    omega

theorem column_until (n j : Nat) (hn : n ≤ j)
    (main : ∀ i, n ≤ i → i < j → R.side i = false) : R.column j = R.column n := by
  induction hn with
  | refl => rfl
  | @step j hn ih =>
    exact (R.main_column j (main j hn (by omega))).trans (ih (fun i hi lt => main i hi (by omega)))

theorem quiet_interrupted (guard : Guard T) (interrupt : Often (fun i => R.side i = true)) :
    Eventually (fun i => R.action i ≠ .reset) := by
  have small : Often (fun i => R.index i ≤ m) := by
    intro n
    obtain ⟨i,hi,side⟩ := interrupt n
    have lt := R.side_bound i side
    have hm := R.mode_bound i
    exact ⟨i,hi,by omega⟩
  obtain ⟨d,hdm,hrec,n,hn⟩ := least_recurring small
  have hpos : 1 ≤ d := by
    obtain ⟨i,_,he⟩ := hrec 0
    rw [← he]
    exact effective_positive (R.exit i).valid (R.exit i).effective
  have modes (i) (hi : n ≤ i) : d < R.column i+2 := by
    obtain ⟨j,hj,side,main⟩ := R.first_side interrupt i
    have same := R.column_until i j hj main
    have bound := R.side_bound j side
    have index := hn j (by omega)
    omega
  have noYes : ¬ Often (fun i => (R.mark i).yes = true ∧ R.index i = d) := by
    by_cases unit : d = 1
    · obtain ⟨j,hj⟩ := guard.units R.row R.mark R.live
        (fun i => (R.exit i).valid) R.row_next
      intro often
      obtain ⟨i,hi,yes,idx⟩ := often j
      exact hj i hi ⟨yes,by simpa [idx,unit] using (R.exit i).effective⟩
    · intro often
      obtain ⟨i,hi,side⟩ := interrupt n
      have fresh := R.side_least i side
      let start := i+1
      have steps (j) : R.row (start+(j+1)) = R.row (start+j) ++ [R.mark (start+j)] :=
        R.row_next (start+j)
      obtain ⟨Q,hQ⟩ := alternate_plan (T := T) (m := m)
        (r := fun j => R.row (start+j)) (e := fun j => R.mark (start+j))
        (by omega) hdm (fun j => R.live _) (fun j => (R.exit _).valid)
        (fun j => (R.exit _).cont) steps
        (fun j => ⟨R.index _,(R.exit _).effective,hn _ (by dsimp [start]; omega)⟩)
        (fun j => by
          obtain ⟨q,hq,yes,idx⟩ := often (start+j)
          have eq : start+(q-start) = q := by omega
          exact ⟨q-start,by omega,by simpa only [eq] using yes,
            by simpa only [eq,idx] using (R.exit q).effective⟩) 0
      let Q' : Plan T m (R.row start) := Q
      have le := leastPlan_minimal A (R.row start) (R.live start) Q'
      have atMode := R.plan_column start
      change (assign A (R.row (i+1)) (R.live (i+1))).column = R.column start at atMode
      rw [fresh] at atMode
      have contra := modes start (by dsimp [start]; omega)
      rw [atMode] at le
      change R.column start ≤ Q.column at le
      omega
  obtain ⟨j,hj⟩ := not_often noYes
  have yesLarge (i) (hi : max n j ≤ i) (yes : (R.mark i).yes = true) : d < R.index i := by
    have ge := hn i (by omega)
    have ne : R.index i ≠ d := fun he => hj i (by omega) ⟨yes,he⟩
    omega
  refine ⟨max n j,fun i hi reset => ?_⟩
  have persists : ∀ q ≥ i+1, d ≤ R.control q := by
    intro q hq
    induction hq with
    | refl => simpa only [R.reset_control i reset] using hdm
    | @step q hq ih =>
      have base : i+1 ≤ q := hq
      exact R.lower_after q hdm ih (yesLarge q (by omega))
  obtain ⟨q,hq,index⟩ := hrec (i+1)
  have no : (R.mark q).yes = false := by
    cases eq : (R.mark q).yes
    · rfl
    · have := yesLarge q (by omega) eq
      omega
  have side : R.side q = true := by
    cases eq : R.side q
    · have := R.main_bound q eq
      have := modes q (by omega)
      omega
    · rfl
  have small := R.no_requires_small q side no
  have big := persists q hq
  omega

end Run

theorem fair (guard : Guard T) (links : ∀ i, Link A (s i) (o i) (s (i+1))) :
    Eventually (fun i => o i ≠ .reset) := by
  let R := Run.extract links
  by_cases side : Often (fun i => R.side i = true)
  · exact R.eventually_actions (R.quiet_interrupted guard side)
  · obtain ⟨n,hn⟩ := not_often side
    exact R.eventually_actions (R.quiet_main_tail n (fun i hi => by
      cases h : R.side i
      · rfl
      · exact False.elim (hn i hi h)))

end Cost.Upper
