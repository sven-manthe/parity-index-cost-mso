import Index.Closed

/-! Composition for arbitrary arrivals. A qualifying state makes room
in the side procedure. On restart only the new main pool is active. -/
namespace Index.Selection.Arena
open Round Classical
noncomputable section

variable {α : Type} {A : Arena α} {v u t n m w : Nat} {C : Batch α}
  {p : Pool α} {x y : α} {M S : Machine α}

def mainBatch (A : Arena α) (n : Nat) (p : Pool α) (C : Batch α) : Batch α :=
  fun x => C x ∧ ∃ y, A.parent x = some y ∧ front n p y > 0

def qualifies (A : Arena α) (v n : Nat) (p : Pool α) (C : Batch α) :=
  A.wins v C (A.mainBatch n p C)

def sideBatch (A : Arena α) (v n : Nat) (p : Pool α) (C : Batch α) : Batch α :=
  fun x => C x ∧ ¬ A.mainBatch n p C x ∧ ¬ A.qualifies v n p C (A.state x)

def continues (A : Arena α) (v n : Nat) (p : Pool α) (C : Batch α) :=
  ∃ x, C x ∧ A.qualifies v n p C (A.state x)

theorem side_width (hw : A.width C (w+1)) (h : A.continues v n p C) :
    A.width (A.sideBatch v n p C) w := by
  obtain ⟨x,hx,qual⟩ := h
  exact hw.smaller (fun _ hy => hy.1) hx (fun y hy eq => hy.2.2 (by rwa [eq]))

theorem to_main (hx : C x) (no : ¬A.sideBatch v n p C x) :
    let D := A.mainBatch n p C
    D (A.via D x) ∧ A.state (A.via D x) = A.state x ∧ A.better v x (A.via D x) := by
  by_cases hm : A.mainBatch n p C x
  · simp only [via,ite_eq_left hm]
    exact ⟨hm,trivial,Routes.refl⟩
  exact via_spec hx (Classical.byContradiction (fun h => no ⟨hx,hm,h⟩))

def fresh (A : Arena α) (v n : Nat) (M S : Machine α) : Machine α := fun p C =>
  let D := A.mainBatch n p C
  let E := A.sideBatch v n p C
  let L := M (front n p) D
  let R := S (back n p) E
  if A.continues v n p C then
    ⟨combine n L.pool R.pool,fun x => if E x then R.go x else L.go (A.via D x)⟩
  else A.simple C

theorem main_width (hw : A.width C w) : A.width (A.mainBatch n p C) w :=
  hw.mono (fun _ hx => hx.1)

theorem fresh_valid (left : A.Valid (w+1) n u M) (right : A.Valid w m t S)
    (hn : 0 < n) (hu : u ≤ v) (ht : t ≤ v) :
    A.Valid (w+1) (n+m) v (A.fresh v n M S) := by
  intro p C hw
  simp only [fresh]
  split
  next h =>
    have gl := left (front n p) _ (main_width (n := n) (p := p) hw)
    have gr := right (back n p) _ (side_width hw h)
    have dis := gl.apart gr (fun _ hl hr => hr.2.1 hl)
    apply merge_good gl gr (fun _ hx => hx.1) (fun _ hx => hx.1) dis
    · intro x hx
      split
      next side => exact .inr (gr.live x side)
      next no => exact .inl (gl.live _ (to_main hx no).1)
    · intro x hx
      split
      next side => exact gr.state _ side
      next no => exact (gl.state _ (to_main hx no).1).trans (to_main hx no).2.1
    · intro x hx
      split
      next side => exact (gr.compare _ side).relax ht
      next no =>
        obtain ⟨hy,_,hb⟩ := to_main hx no
        exact hb.trans ((gl.compare _ hy).relax hu)
    · intro x hx
      have no : ¬A.sideBatch v n p C x := fun s => s.2.1 hx
      simp only [ite_eq_right no,via,ite_eq_left hx]
    · intro x hx
      simp only [ite_eq_left hx]
  next => exact (A.simple_good C v).weaken (by omega) (Nat.le_refl _)

theorem continued_front (left : A.Valid (w+1) n u M)
    (hw : A.width C (w+1)) (h : A.continues v n p C) :
    front n (A.fresh v n M S p C).pool = (M (front n p) (A.mainBatch n p C)).pool := by
  simp only [fresh,ite_eq_left h]
  exact front_combine (left (front n p) _ (main_width (n := n) (p := p) hw)).cap

theorem continued_back (left : A.Valid (w+1) n u M) (right : A.Valid w m t S)
    (hw : A.width C (w+1)) (h : A.continues v n p C) :
    back n (A.fresh v n M S p C).pool = (S (back n p) (A.sideBatch v n p C)).pool := by
  have gl := left (front n p) _ (main_width (n := n) (p := p) hw)
  have gr := right (back n p) _ (side_width hw h)
  simp only [fresh,ite_eq_left h]
  exact back_combine gl.cap (gl.apart gr (fun _ hl hr => hr.2.1 hl))

theorem main_go (h : A.continues v n p C) (hx : A.mainBatch n p C x) :
    (A.fresh v n M S p C).go x = (M (front n p) (A.mainBatch n p C)).go x := by
  simp only [fresh,ite_eq_left h,ite_eq_right (show ¬A.sideBatch v n p C x from fun s => s.2.1 hx),
    via,ite_eq_left hx]

theorem restart_front (hn : 0 < n) (h : ¬A.continues v n p C) (hx : C x) :
    front n (A.fresh v n M S p C).pool ((A.fresh v n M S p C).go x) > 0 := by
  have g := A.simple_good C v
  have le := Nat.le_trans (g.cap ((A.simple C).go x)) hn
  simp only [fresh,ite_eq_right h,front,ite_eq_left le]
  exact g.live x hx

theorem main_live (left : A.Valid (w+1) n u M) (hn : 0 < n)
    (hw : A.width C (w+1)) (hx : A.mainBatch n p C x) :
    front n (A.fresh v n M S p C).pool ((A.fresh v n M S p C).go x) > 0 := by
  by_cases h : A.continues v n p C
  · rw [continued_front left hw h,main_go h hx]
    exact (left (front n p) _ (main_width (n := n) (p := p) hw)).live _ hx
  exact restart_front hn h hx.1

theorem main_route (left : A.Valid (w+1) n u M) (hw : A.width C (w+1))
    (hx : A.mainBatch n p C x) :
    A.better u x ((A.fresh v n M S p C).go x) := by
  by_cases h : A.continues v n p C
  · rw [main_go h hx]
    exact (left (front n p) _ (main_width (n := n) (p := p) hw)).compare _ hx
  simp only [fresh,ite_eq_right h]
  exact (A.simple_good C u).compare x hx.1

theorem restart_strict (hx : A.mainBatch n p C x) (h : ¬A.continues v n p C) :
    ¬A.better v ((A.fresh v n M S p C).go x) x := by
  simp only [fresh,ite_eq_right h]
  intro le
  apply h
  refine ⟨x,hx.1,x,hx,rfl,fun y hy sy => ?_⟩
  have best := (best_spec (A := A) (C := C) (x := x) (a := v)
    ⟨x,hx.1,rfl⟩).2.2 y hy sy
  exact best.trans le

theorem stays_side (left : A.Valid (w+1) n u M) (hn : 0 < n)
    (hw : A.width C (w+1)) (hx : C x)
    (out : ¬front n (A.fresh v n M S p C).pool ((A.fresh v n M S p C).go x) > 0) :
    A.continues v n p C ∧ A.sideBatch v n p C x ∧
    (A.fresh v n M S p C).go x = (S (back n p) (A.sideBatch v n p C)).go x := by
  have h : A.continues v n p C :=
    Classical.byContradiction (fun no => out (restart_front hn no hx))
  rw [continued_front left hw h] at out
  by_cases side : A.sideBatch v n p C x
  · exact ⟨h,side,by simp only [fresh,ite_eq_left h,ite_eq_left side]⟩
  simp only [fresh,ite_eq_left h,ite_eq_right side] at out
  exact False.elim (out ((left (front n p) _ (main_width (n := n) (p := p) hw)).live _ (to_main hx side).1))
end
end Index.Selection.Arena
