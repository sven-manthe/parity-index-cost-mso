import Cost.Route

/-! Closed procedure at even priority 2s. Keep every old candidate
in the smaller palette, even at unreserved states. -/
namespace Cost.Routing.Data
open Index Index.Round Index.Selection Index.Selection.Arena Classical
noncomputable section

variable {α : Type} (A : Data α) (s v : Nat) (p : Pool α) (C : Batch α)

def Old (x : α) := (A.rank s).stamp x = (A.rank s).high p
def old : Batch α := fun x => C x ∧ A.Old s p x
def low : Batch α := fun x => C x ∧ ¬ A.Old s p x
def free (q : Nat) := A.num.wins v C (A.low s p C) q
def young : Batch α := fun x => A.low s p C x ∧ A.free s v p C (A.num.state x)
def reserve := ∃ x, C x ∧ ¬A.free s v p C (A.num.state x)

def split (n : Nat) (L R : Machine α) : Plan α :=
  let D := A.old s p C
  let E := A.young s v p C
  let left := L (front n p) D
  let right := R (back n p) E
  if A.reserve s v p C then
    ⟨combine n left.pool right.pool,fun x =>
      if E x then right.go x else left.go (A.num.via D x)⟩
  else
    let B := A.num.simple (A.low s p C)
    ⟨B.pool,fun x => B.go (A.num.via (A.low s p C) x)⟩

def closed (n : Nat) (L R : Machine α) : Machine α :=
  fun p C => A.split s v p C n L R

variable {A s v p C} {x : α} {n m u w : Nat} {L R : Machine α}

theorem old_width (hw : A.num.width C w) : A.num.width (A.old s p C) w :=
  hw.mono (fun _ hx => hx.1)

theorem young_width (hw : A.num.width C (w+1)) (h : A.reserve s v p C) :
    A.num.width (A.young s v p C) w := by
  obtain ⟨x,hx,bad⟩ := h
  exact hw.smaller (fun _ hy => hy.1.1) hx (fun y hy eq => bad (eq ▸ hy.2))

theorem divert (hx : C x) (no : ¬A.young s v p C x) :
    let y := A.num.via (A.old s p C) x
    A.old s p C y ∧ A.num.state y = A.num.state x ∧ A.num.better u x y ∧
    (¬ A.Old s p x → ¬ A.num.better v y x) := by
  by_cases isOld : A.Old s p x
  · have mem : A.old s p C x := ⟨hx,isOld⟩
    simp only [via,ite_eq_left mem]
    exact ⟨mem,trivial,Routes.refl,fun bad => False.elim (bad isOld)⟩
  have freeFail : ¬A.free s v p C (A.num.state x) := fun h => no ⟨⟨hx,isOld⟩,h⟩
  let z := A.num.best C x
  obtain ⟨cz,sz,best⟩ := best_spec (A := A.num) (C := C) (x := x) (a := v) ⟨x,hx,rfl⟩
  have oz : A.Old s p z := Classical.byContradiction fun ne =>
    freeFail ⟨z,⟨cz,ne⟩,sz,best⟩
  have has : A.num.has (A.old s p C) (A.num.state x) := ⟨z,⟨cz,oz⟩,sz⟩
  obtain ⟨oy,sy,miny⟩ := best_spec (a := v) has
  have full (w) (inC : C w) (st : A.num.state w = A.num.state x) :=
    (best w inC st).trans (miny z ⟨cz,oz⟩ sz)
  have strict : ¬A.num.better v (A.num.best (A.old s p C) x) x :=
    fun ge => freeFail ⟨x,⟨hx,isOld⟩,rfl,fun w cw sw => (full w cw sw).trans ge⟩
  have cmp : A.num.better u x (A.num.best (A.old s p C) x) := by
    rcases Nat.le_total u v with le|le
    · exact better.ordered.resolve_right (fun opp => strict (opp.relax le))
    · exact (full x hx rfl).relax le
  have ne : ¬ A.old s p C x := fun h => isOld h.2
  simp only [via,ite_eq_right ne]
  exact ⟨oy,sy,cmp,fun _ => strict⟩


theorem closed_valid (left : A.num.Valid (w+1) n u L) (right : A.num.Valid w m u R)
    (pos : 0 < n) (le : u ≤ v) :
    A.num.Valid (w+1) (n+m) v (A.closed s v n L R) := by
  intro p C hw
  simp only [closed,split]
  split
  next h =>
    have gl := left (front n p) _ (old_width (s := s) (p := p) hw)
    have gr := right (back n p) _ (young_width hw h)
    have dis := gl.apart gr (fun _ hl hr => hr.1.2 hl.2)
    apply merge_good gl gr (fun _ hx => hx.1) (fun _ hx => hx.1.1) dis
    · intro x hx
      split
      next side => exact .inr (gr.live x side)
      next no => exact .inl (gl.live _ (divert (u := u) hx no).1)
    · intro x hx
      split
      next side => exact gr.state _ side
      next no =>
        obtain ⟨oy,sy,_⟩ := divert (u := u) hx no
        exact (gl.state _ oy).trans sy
    · intro x hx
      split
      next side => exact (gr.compare _ side).relax le
      next no =>
        obtain ⟨oy,_,cmp,_⟩ := divert (u := u) hx no
        exact (cmp.trans (gl.compare _ oy)).relax le
    · intro x hx
      have ne : ¬A.young s v p C x := fun hh => hh.1.2 hx.2
      simp only [ite_eq_right ne,via,ite_eq_left hx]
    · intro x hx
      simp only [ite_eq_left hx]
  next h =>
    have g := A.num.simple_good (A.low s p C) v
    have win (x : α) (hx : C x) : A.free s v p C (A.num.state x) :=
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

theorem reserved_of_survival {y : α} (hy : (A.closed s v n L R p C).pool y > 0) (old : A.Old s p y) :
    A.reserve s v p C := by
  apply Classical.byContradiction
  intro no
  simp only [closed,split,ite_eq_right no] at hy
  exact ((A.num.simple_good (A.low s p C) v).selected y hy).2 old

theorem halves (left : A.num.Valid (w+1) n u L) (right : A.num.Valid w m u R)
    (hw : A.num.width C (w+1)) (h : A.reserve s v p C) :
    front n (A.closed s v n L R p C).pool = (L (front n p) (A.old s p C)).pool ∧
    back n (A.closed s v n L R p C).pool = (R (back n p) (A.young s v p C)).pool := by
  have gl := left (front n p) _ (old_width (s := s) (p := p) hw)
  have gr := right (back n p) _ (young_width hw h)
  simp only [closed,split,ite_eq_left h]
  exact ⟨front_combine gl.cap,back_combine gl.cap (gl.apart gr (fun _ hl hr => hr.1.2 hl.2))⟩


theorem effects (left : A.num.Valid (w+1) n u L) (right : A.num.Valid w m u R)
    (le : u ≤ v) (hw : A.num.width C (w+1)) (h : A.reserve s v p C) (hx : C x) :
    let y := (A.closed s v n L R p C).go x
    A.num.better u x y ∧
    ((A.old s p C x ∧ A.Old s p y ∧ y = (L (front n p) (A.old s p C)).go x) ∨
     (A.young s v p C x ∧ ¬ A.Old s p y ∧ y = (R (back n p) (A.young s v p C)).go x) ∨
     (¬ A.num.better v y x)) := by
  have gl := left (front n p) _ (old_width (s := s) (p := p) hw)
  have gr := right (back n p) _ (young_width hw h)
  simp only [closed,split,ite_eq_left h]
  split
  next side =>
    exact ⟨gr.compare x side,.inr (.inl ⟨side,(gr.selected _ (gr.live x side)).1.2,rfl⟩)⟩
  next no =>
    obtain ⟨oy,_,cmp,strict⟩ := divert (u := u) hx no
    refine ⟨cmp.trans (gl.compare _ oy),?_⟩
    by_cases old : A.Old s p x
    · have mem : A.old s p C x := ⟨hx,old⟩
      simp only [via,ite_eq_left mem]
      exact .inl ⟨mem,(gl.selected _ (gl.live x mem)).2,trivial⟩
    exact .inr (.inr (fun back => strict old (((gl.compare _ oy).relax le).trans back)))

end
end Cost.Routing.Data
