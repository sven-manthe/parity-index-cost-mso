import Cost.ProjectionSafety

namespace Cost.Projection
open Index
open Cost.Machine.Shape
open Cost.Row
open Cost.Row.Binary (Node node child child_eq)

variable {α S : Type} {T : Tree (α × Bool)} {restart : Addr → Bool}

private abbrev View (S : Type) := Fin 7 × Option S × Nat × Bool

private def view (state : Addr → S) : Node → View S
  | .start => (0,none,0,false)
  | .pad => (1,none,0,false)
  | .stop => (2,none,0,false)
  | .row r => (3,some (state r),0,false)
  | .cell r h => (4,some (state r),h,false)
  | .slot r h => (5,some (state r),h,false)
  | .mark r e => (6,some (state r),e.slot,e.yes)

private abbrev Facts (state : Addr → S) := ∀ r r', state r = state r' →
  T.len r = T.len r' ∧ T.bot r = T.bot r' ∧ T.top r = T.top r' ∧
  T.flag r = T.flag r' ∧ T.stop r = T.stop r' ∧ restart r = restart r' ∧
  ∀ e, state (r ++ [e]) = state (r' ++ [e])

private theorem view_congr {state : Addr → S} (facts : Facts (T := T) (restart := restart) state)
    {u v : Node} (eq : view state u = view state v) :
    emit T restart u = emit T restart v ∧
      ∀ d, view state (child T u d) = view state (child T v d) := by
  classical
  cases u <;> cases v <;> simp [view] at eq
  case start.start => exact ⟨rfl,fun _ => rfl⟩
  case pad.pad => exact ⟨rfl,fun _ => rfl⟩
  case stop.stop => exact ⟨rfl,fun _ => rfl⟩
  case row.row r r' =>
    obtain ⟨_,_,_,_,_,rst,_⟩ := facts r r' eq
    refine ⟨by simp [emit,rst],?_⟩
    intro d
    cases d <;> simp [child,view,eq]
  case cell.cell r h r' h' =>
    obtain ⟨eq,rfl⟩ := eq
    obtain ⟨len,bot,top,flags,_,_,_⟩ := facts r r' eq
    refine ⟨by simp [emit,len,bot,top,flags],?_⟩
    intro d
    by_cases inside : h < T.len r'
    · cases d <;> simp [child,view,eq,len,inside]
    · simp [child,view,len,inside]
  case slot.slot r h r' h' =>
    obtain ⟨eq,rfl⟩ := eq
    refine ⟨rfl,?_⟩
    intro d
    cases d <;> by_cases zero : h = 0 <;> simp [child,view,eq,zero]
  case mark.mark r e r' e' =>
    obtain ⟨eq,slot,yes⟩ := eq
    have same : e = e' := by cases e; cases e'; simp_all
    subst e'
    obtain ⟨_,_,_,flags,stop,_,step⟩ := facts r r' eq
    have flagEq (h : Nat) : allFlags T r h = allFlags T r' h := by
      induction h with
      | zero => rfl
      | succ h ih => simp only [allFlags,ih,flags]
    refine ⟨by simp [emit,flagEq,stop],?_⟩
    intro d
    cases d
    · by_cases s : T.stop r e
      · simp [stop] at s
        simp [child,stop,s]
      · simp [stop] at s
        simp [child,stop,s,view,step]
    · rfl

private theorem finite_bound (ls : Listing S) (state : Addr → S)
    (same : ∀ r r', state r = state r' → T.len r = T.len r') :
    ∃ b, ∀ r, T.len r ≤ b := by
  classical
  let rep (x : S) := if h : ∃ r, state r = x then h.choose else []
  let widths := ls.elems.map (fun x => T.len (rep x))
  have bound (xs : List Nat) (n : Nat) (h : n ∈ xs) :
      n ≤ xs.foldr max 0 := by
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih hm) (Nat.le_max_right ..)
  refine ⟨widths.foldr max 0,fun r => bound widths _ ?_⟩
  have repEq : state (rep (state r)) = state r := by
    unfold rep
    rw [dite_eq_left (show ∃ r', state r' = state r from ⟨r,rfl⟩)]
    exact Exists.choose_spec (show ∃ r', state r' = state r from ⟨r,rfl⟩)
  exact List.mem_map.mpr ⟨state r,ls.covers _,same _ _ repEq⟩

private abbrev BoundedView (S : Type) (b : Nat) := Fin 7 × Option S × Fin (b+1) × Bool

private def boundedView (b : Nat) (v : View S) : BoundedView S b :=
  (v.1,v.2.1,⟨min v.2.2.1 b,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,v.2.2.2)

private theorem full_view {state : Addr → S} {b : Nat}
    (cap : ∀ r, T.len r ≤ b) (a : List Bool) :
    (view state (node T a)).2.2.1 ≤ b := by
  have h := reached T a
  cases e : node T a
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · rw [e] at h
    rename_i r j
    exact Nat.le_trans h.2 (cap r)
  · rw [e] at h
    rename_i r j
    exact Nat.le_trans (Nat.le_of_lt h.2) (cap r)
  · rw [e] at h
    rename_i r mark
    exact Nat.le_trans (Nat.le_of_lt h.2.1) (cap r)

private theorem boundedView_inj {a b : View S} {n : Nat}
    (ha : a.2.2.1 ≤ n) (hb : b.2.2.1 ≤ n)
    (eq : boundedView n a = boundedView n b) : a = b := by
  obtain ⟨a,q,i,d⟩ := a
  obtain ⟨b,r,j,e⟩ := b
  simp [boundedView,Nat.min_eq_left ha,Nat.min_eq_left hb,Fin.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  rfl

/-- Finite generators at round entries yield finite generators on
the actual binary input, including side slots, overflow and padding. -/
theorem encode_regular [DecidableEq α] (symbols : Listing α)
    (regular : Regular T restart) : ∃ n, Generated (numInput symbols (encode T restart)) n := by
  obtain ⟨S,ls,state,facts⟩ := regular
  obtain ⟨b,cap⟩ := finite_bound (T := T) ls state (fun r r' eq => (facts r r' eq).1)
  let listing : Listing (BoundedView S b) := (Listing.fin _).prod
    (ls.option.prod ((Listing.fin _).prod Listing.bool))
  refine ⟨listing.elems.length,generated_of_congruence listing
    (fun u => boundedView b (view state (node T u))) ?_⟩
  intro u v eq
  have raw : view state (node T u) = view state (node T v) :=
    boundedView_inj (full_view cap u) (full_view cap v) eq
  have ⟨symbol,children⟩ := view_congr (T := T) (restart := restart) facts raw
  refine ⟨by exact congrArg (alphabet symbols).code symbol,fun d => ?_⟩
  rw [child_eq,child_eq,children d]

end Cost.Projection
