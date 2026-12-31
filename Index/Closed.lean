import Index.Pool

/-! One step of the closed procedure. Only the previous slots, their
greatest index, and the incoming batch are used at a child. -/
namespace Index.Selection.Arena
open Round Classical
noncomputable section

variable {α : Type} {A : Arena α} {v u n w : Nat} {C D : Batch α}
  {p : Pool α} {x y : α} {M : Machine α}

def below (A : Arena α) (i j : A.R) := i = j ∨ A.lt i j

theorem below.trans {i j k : A.R} (e : A.below i j) (f : A.below j k) : A.below i k := by
  rcases e with rfl|e
  · exact f
  rcases f with rfl|f
  · exact .inr e
  exact .inr (A.trans e f)

theorem irreflexive (A : Arena α) (i : A.R) : ¬A.lt i i := by
  induction i using A.wf.induction with
  | h i ih => exact fun lt => ih _ lt lt

def maximum (A : Arena α) (p : Pool α) (i : A.R) :=
  (∃ x, p x > 0 ∧ A.stamp x = i) ∧ ∀ x, p x > 0 → A.below (A.stamp x) i

/-- Only the value on finite nonempty previous pools matters. -/
def high (A : Arena α) (p : Pool α) :=
  if h : ∃ i, A.maximum p i then choose h else A.base

theorem high_spec (xs : List α) (mem : ∀ x, x ∈ xs ↔ p x > 0)
    (live : ∃ x, p x > 0) : A.maximum p (A.high p) := by
  have best (l : List α) (ne : ∃ x, x ∈ l) :
      ∃ x ∈ l, ∀ y ∈ l, A.below (A.stamp y) (A.stamp x) := by
    induction l with
    | nil => simp at ne
    | cons x l ih =>
      by_cases existsY : ∃ y, y ∈ l
      · obtain ⟨y,hy,le⟩ := ih existsY
        by_cases small : A.below (A.stamp x) (A.stamp y)
        · exact ⟨y,List.mem_cons_of_mem _ hy,fun z hz =>
            (List.mem_cons.mp hz).elim (fun eq => eq.symm ▸ small) (le z)⟩
        have rev : A.below (A.stamp y) (A.stamp x) :=
          .inr (((A.total x y).resolve_left (fun e => small (.inl e))).resolve_left
            (fun h => small (.inr h)))
        exact ⟨x,List.mem_cons_self,fun z hz =>
          (List.mem_cons.mp hz).elim (fun eq => .inl (congrArg _ eq))
            (fun h => (le z h).trans rev)⟩
      exact ⟨x,List.mem_cons_self,fun z hz =>
        (List.mem_cons.mp hz).elim (fun eq => .inl (congrArg _ eq))
          (fun h => (existsY ⟨z,h⟩).elim)⟩
  obtain ⟨x,hx⟩ := live
  obtain ⟨y,hy,le⟩ := best xs ⟨x,(mem x).mpr hx⟩
  have h : ∃ i, A.maximum p i :=
    ⟨_,⟨y,(mem y).mp hy,rfl⟩,fun z hz => le z ((mem z).mpr hz)⟩
  rw [high,dite_eq_left h]
  exact choose_spec h

/-- Some element of D attains the best outer ceiling in its state. -/
def wins (A : Arena α) (v : Nat) (C D : Batch α) (s : Nat) :=
  ∃ x, D x ∧ A.state x = s ∧ ∀ y, C y → A.state y = s → A.better v y x

def via (A : Arena α) (D : Batch α) (x : α) := if D x then x else A.best D x

theorem via_spec (hx : C x) (win : A.wins v C D (A.state x)) :
    D (A.via D x) ∧ A.state (A.via D x) = A.state x ∧ A.better v x (A.via D x) := by
  unfold via
  split
  · exact ⟨by assumption,rfl,Routes.refl⟩
  obtain ⟨y,hy,sy,comp⟩ := win
  obtain ⟨hc,he,hb⟩ := best_spec (a := v) (A := A) (C := D) (x := x) ⟨y,hy,sy⟩
  exact ⟨hc,he,(comp x hx rfl).trans (hb y hy sy)⟩

/-- Kept if the state has no winning nonold rival. -/
def outside (A : Arena α) (p : Pool α) (C : Batch α) : Batch α :=
  fun x => C x ∧ A.stamp x ≠ A.high p

def free (A : Arena α) (v : Nat) (p : Pool α) (C : Batch α) :=
  A.wins v C (A.outside p C)

def reserved (A : Arena α) (v : Nat) (p : Pool α) (C : Batch α) : Batch α :=
  fun x => C x ∧ ¬ A.free v p C (A.state x)

def younger (A : Arena α) (v : Nat) (p : Pool α) (C : Batch α) : Batch α :=
  fun x => A.outside p C x ∧ A.free v p C (A.state x)

def protectedAt (A : Arena α) (v : Nat) (p : Pool α) (C : Batch α) :=
  ∃ x, A.reserved v p C x

theorem younger_width (hw : A.width C (w+1)) (h : A.protectedAt v p C) :
    A.width (A.younger v p C) w := by
  obtain ⟨x,hx,bad⟩ := h
  exact hw.smaller (fun _ hy => hy.1.1) hx (fun y hy eq => bad (eq ▸ hy.2))

theorem via_out (hx : C x) (win : A.free v p C (A.state x)) :
    A.younger v p C (A.via (A.outside p C) x) ∧
    A.state (A.via (A.outside p C) x) = A.state x ∧
    A.better v x (A.via (A.outside p C) x) := by
  obtain ⟨hc,he,hb⟩ := via_spec hx win
  exact ⟨⟨hc,by rwa [he]⟩,he,hb⟩

/-- At reserved states the raw minimizer is old. Every nonold
competitor strictly loses the outer comparison. -/
theorem reserved_min (hx : A.reserved v p C x) :
    let y := (A.simple (A.reserved v p C)).go x
    A.stamp y = A.high p ∧ (A.stamp x ≠ A.high p → ¬ A.better v y x) := by
  let L := A.simple (A.reserved v p C)
  have g : A.Good (A.reserved v p C) 1 v L := simple_good _ _ _
  have mem := g.selected _ (g.live x hx)
  have best (z : α) (hz : C z) (st : A.state z = A.state x) :
      A.better v z (L.go x) :=
    (best_spec (A := A) (x := x) (C := A.reserved v p C) ⟨x,hx,rfl⟩).2.2 z
      ⟨hz,by rw [st]; exact hx.2⟩ st
  exact ⟨Classical.byContradiction (fun h => hx.2 ⟨_,⟨mem.1,h⟩,g.state _ hx,best⟩),
    fun ne le => hx.2 ⟨x,⟨hx.1,ne⟩,rfl,fun z hz st => (best z hz st).trans le⟩⟩

def closed (A : Arena α) (v : Nat) (M : Machine α) : Machine α := fun p C =>
  let L := A.simple (A.reserved v p C)
  let R := M (back 1 p) (A.younger v p C)
  if A.protectedAt v p C then
    ⟨combine 1 L.pool R.pool,fun x =>
      if A.free v p C (A.state x) then R.go (A.via (A.outside p C) x) else L.go x⟩
  else
    let B := A.simple (A.outside p C)
    ⟨B.pool,fun x => B.go (A.via (A.outside p C) x)⟩

theorem closed_valid (ok : A.Valid w n u M) (le : u ≤ v) :
    A.Valid (w+1) (1+n) v (A.closed v M) := by
  intro p C hw
  unfold closed
  dsimp only
  split
  next h =>
    have gl := A.simple_good (A.reserved v p C) v
    have gr := ok (back 1 p) _ (younger_width hw h)
    have dis := gl.apart gr (fun _ hl hr => hl.2 hr.2)
    apply merge_good gl gr (fun _ hx => hx.1) (fun _ hx => hx.1.1) dis
    · intro x hx
      split
      next win => exact .inr (gr.live _ (via_out hx win).1)
      next lose => exact .inl (gl.live _ ⟨hx,lose⟩)
    · intro x hx
      split
      next win =>
        obtain ⟨hy,he,_⟩ := via_out hx win
        exact (gr.state _ hy).trans he
      next lose => exact gl.state _ ⟨hx,lose⟩
    · intro x hx
      split
      next win =>
        obtain ⟨hy,_,hb⟩ := via_out hx win
        exact hb.trans ((gr.compare _ hy).relax le)
      next lose => exact gl.compare _ ⟨hx,lose⟩
    · intro x hx
      simp only [ite_eq_right hx.2]
    · intro x hx
      simp only [ite_eq_left hx.2,via,ite_eq_left hx.1]
  next h =>
    have g := A.simple_good (A.outside p C) v
    have win (x : α) (hx : C x) : A.free v p C (A.state x) :=
      Classical.byContradiction (fun bad => h ⟨x,hx,bad⟩)
    exact ⟨fun x => Nat.le_trans (g.cap x) (by omega),
      fun x hx => (g.selected x hx).1,g.unique,
      fun x hx => g.live _ (via_spec hx (win x hx)).1,
      fun x hx => (g.state _ (via_spec hx (win x hx)).1).trans (via_spec hx (win x hx)).2.1,
      fun x hx => (via_spec hx (win x hx)).2.2.trans (g.compare _ (via_spec hx (win x hx)).1),
      fun x hx => by
        have out := g.selected x hx
        simp only [via,ite_eq_left out]
        exact g.fixed x hx⟩

theorem protected_of_survivor (hy : (A.closed v M p C).pool y > 0)
    (ey : A.stamp y = A.high p) : A.protectedAt v p C := by
  apply Classical.byContradiction
  intro no
  simp only [closed,ite_eq_right no] at hy
  exact ((A.simple_good (A.outside p C) v).selected y hy).2 ey

theorem closed_back (ok : A.Valid w n u M) (hw : A.width C (w+1))
    (h : A.protectedAt v p C) :
    back 1 (A.closed v M p C).pool = (M (back 1 p) (A.younger v p C)).pool := by
  have gl := A.simple_good (A.reserved v p C) v
  have gr := ok (back 1 p) _ (younger_width hw h)
  simp only [closed,ite_eq_left h]
  exact back_combine gl.cap (gl.apart gr (fun _ hl hr => hl.2 hr.2))

theorem closed_old (ok : A.Valid w n u M) (hw : A.width C (w+1))
    (h : A.protectedAt v p C) (hx : C x) :
    A.stamp ((A.closed v M p C).go x) = A.high p ↔ ¬A.free v p C (A.state x) := by
  simp only [closed,ite_eq_left h]
  split
  next win =>
    have gr := ok (back 1 p) _ (younger_width hw h)
    have ne := (gr.selected _ (gr.live _ (via_out hx win).1)).1.2
    exact ⟨fun eq => False.elim (ne eq),fun no => False.elim (no win)⟩
  next lose => exact ⟨fun _ => lose,fun _ => (reserved_min ⟨hx,lose⟩).1⟩

theorem closed_strict (ok : A.Valid w n u M) (hw : A.width C (w+1))
    (h : A.protectedAt v p C) (hx : C x) (ex : A.stamp x ≠ A.high p)
    (ey : A.stamp ((A.closed v M p C).go x) = A.high p) :
    ¬ A.better v ((A.closed v M p C).go x) x := by
  have no := (closed_old ok hw h hx).mp ey
  simp only [closed,ite_eq_left h,ite_eq_right no]
  exact (reserved_min ⟨hx,no⟩).2 ex

theorem closed_outer (ok : A.Valid w n u M) (hw : A.width C (w+1))
    (h : A.protectedAt v p C) (hx : C x) (ex : A.stamp x ≠ A.high p)
    (ey : A.stamp ((A.closed v M p C).go x) ≠ A.high p) :
    A.younger v p C x ∧
    (A.closed v M p C).go x = (M (back 1 p) (A.younger v p C)).go x := by
  have win := Classical.byContradiction (fun no => ey ((closed_old ok hw h hx).mpr no))
  exact ⟨⟨⟨hx,ex⟩,win⟩,by simp only [closed,ite_eq_left h,ite_eq_left win,via,
    ite_eq_left (show A.outside p C x from ⟨hx,ex⟩)]⟩
end
end Index.Selection.Arena
