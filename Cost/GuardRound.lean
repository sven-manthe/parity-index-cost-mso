import Cost.GuardPath

namespace Cost.Projection.Guard
open Index.Round Index.Factor
open Cost.Machine.Shape Cost.Row Cost.Row.Binary

variable {α : Type} {T : Tree (α × Bool)} {restart : Row.Addr → Bool}
  {δ : Nat → Bool} {u : Address} {r : Row.Addr}

theorem On.more (h : On δ u) : ∃ d, On δ (u++[d]) := by
  refine ⟨δ u.length,?_⟩
  unfold On at h
  simp only [On,List.length_append,List.length_cons,List.length_nil,Odd.pref_succ,h]

def LiveRay (T : Tree (α × Bool)) (δ : Nat → Bool) :=
  ∀ u, On δ u → node T u ≠ .pad

theorem LiveRay.turn (live : LiveRay T δ) (atU : node T u = .row r)
    {h : Nat} (onC : On δ (along u h)) :
    ∃ k, k < T.len r ∧ On δ (slotAt u k) := by
  suffices ∀ n j, T.len r ≤ j+n → On δ (along u j) →
      ∃ k, k < T.len r ∧ On δ (slotAt u k) from this (T.len r) h (by omega) onC
  intro n
  induction n with
  | zero =>
    intro j ge onJ
    obtain ⟨d,h⟩ := onJ.more
    have ne := live _ h
    change T.len r ≤ j at ge
    rcases Nat.eq_or_lt_of_le ge with eq|lt
    · simp [child_eq,cell_at atU _ (Nat.le_of_eq eq.symm),child,eq] at ne
    · simp [child_eq,overrun atU lt,child] at ne
  | succ n ih =>
    intro j ge onJ
    obtain ⟨d,h⟩ := onJ.more
    cases d with
    | false => exact ih (j+1) (by omega) (by rw [along_succ]; exact h)
    | true =>
      rcases Nat.lt_trichotomy j (T.len r) with lt|eq|gt
      · exact ⟨j,lt,h⟩
      · have ne := live _ h
        rw [child_eq,cell_at atU _ (Nat.le_of_eq eq)] at ne; simp [child,eq] at ne
      · have ne := live _ h
        simp [child_eq,overrun atU gt,child] at ne

theorem LiveRay.round (live : LiveRay T δ) (onU : On δ u)
    (row : IsRow (encode T restart) u) :
    ∃ e : Mark, IsCell (encode T restart) (along u e.slot) ∧
      (∃ b, encode T restart (markAt u e) = .mark e.yes b false) ∧
      On δ (markAt u e ++ [false]) ∧ IsRow (encode T restart) (markAt u e ++ [false]) := by
  obtain ⟨r,atU⟩ := row_of_encoded row
  have onC : On δ (along u 0) := by
    obtain ⟨d,h⟩ := onU.more
    cases d
    · exact h
    · have ne := live _ h; simp [child_eq,atU,child] at ne
  obtain ⟨k,inside,atSlot⟩ := live.turn atU onC
  have slot : node T (slotAt u k) = .slot r k := cell_slot (cell_at atU _ (Nat.le_of_lt inside)) inside
  obtain ⟨d,onD⟩ := atSlot.more
  let e : Mark := ⟨!d,k⟩
  have valid : Valid T r e := by
    refine ⟨inside,?_⟩
    intro hy
    by_cases zero : k = 0
    · have ne := live _ onD
      simp [e] at hy
      rw [child_eq,slot] at ne; simp [child,zero,hy] at ne
    · exact Nat.pos_of_ne_zero zero
  have mark : On δ (markAt u e) := by simpa [e,markAt] using onD
  have edge := address_mark atU valid
  obtain ⟨a,step⟩ := mark.more
  have ne := live _ step
  cases a with
  | true => simp [child_eq,edge,child] at ne
  | false =>
    have ns : ¬ T.stop r e := by
      intro stop
      obtain ⟨d,more⟩ := step.more
      have dead := live _ more
      rw [child_eq,child_eq,edge] at dead; simp [child,stop] at dead
    exact ⟨e,(inside_iff atU).mpr inside,(mark_iff atU inside).mpr ⟨valid,ns⟩,step,
      ⟨restart (r++[e]),by simp [encode,child_eq,edge,child,ns,emit]⟩⟩

theorem LiveRay.route (live : LiveRay T δ) (restart : Row.Addr → Bool) :
    ∃ U E, Route (encode T restart) U E ∧ ∀ i, On δ (U i) := by
  let S := {u : Address // On δ u ∧ IsRow (encode T restart) u}
  have first : On δ [false] := by
    obtain ⟨d,h⟩ := (show On δ [] from rfl).more
    cases d with
    | false => exact h
    | true => exact False.elim (live _ h rfl)
  let x : S := ⟨[false],first,⟨restart [],rfl⟩⟩
  have more (s : S) := live.round s.property.1 s.property.2
  let e (s : S) := (more s).choose
  let next (s : S) : S := ⟨markAt s.val (e s) ++ [false],(more s).choose_spec.2.2⟩
  let f : Nat → S := Nat.rec x (fun _ s => next s)
  exact ⟨fun i => (f i).val,fun i => e (f i),
    ⟨fun i => (f i).property.2,fun i => (more (f i)).choose_spec.1,
     fun i => (more (f i)).choose_spec.2.1,fun i => rfl⟩,fun i => (f i).property.1⟩

variable {U : Nat → Address} {E : Nat → Mark}

theorem inspect (R : Route (encode T restart) U E) (onR : ∀ i, On δ (U i)) {n i}
    (lo : (U i).length ≤ n) (hi : n < (U (i+1)).length) :
    (barred (encode T restart (Odd.pref δ n)) = true → encode T restart (U i) = .row true) ∧
    (unitYes (encode T restart (Odd.pref δ n)) = true →
      encode T restart (markAt (U i) (E i)) = .mark true true false) := by
  obtain ⟨r,atU⟩ := row_of_encoded (R.rows i)
  have inside := (inside_iff atU).mp (R.inside i)
  rcases segment R onR lo hi with root|⟨h,lt,atC⟩|atS|atM
  · rw [root]
    obtain ⟨b,row⟩ := R.rows i
    rw [row]
    cases b <;> simp [barred,unitYes]
  · have cell := Nat.lt_of_le_of_lt lt inside
    simp [atC,encode,cell_at atU h (Nat.le_of_lt cell),emit,cell,barred,unitYes]
  · have slot := cell_slot (cell_at atU _ (Nat.le_of_lt inside)) inside
    simp [atS,slotAt,encode,slot,emit,barred,unitYes]
  · obtain ⟨b,mark⟩ := R.marks i
    rw [atM,mark]
    cases b <;> cases (E i).yes <;> simp [barred,unitYes]

end Cost.Projection.Guard
