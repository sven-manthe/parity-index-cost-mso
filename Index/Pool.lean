import Index.Progress

/-! Local finite selection. A positive slot number denotes an active
occurrence. Zero denotes absence. The same label can be reused in
different states at the same address. -/
namespace Index.Selection
open Round
noncomputable section
open Classical

abbrev Batch (α : Type) := α → Prop
abbrev Pool (α : Type) := α → Nat

structure Plan (α : Type) where
  pool : Pool α
  go : α → α

structure Arena (α : Type) where
  state : α → Nat
  raw : α → Nat
  /-- The indices are used only to define local tables. -/
  R : Type
  base : R
  stamp : α → R
  lt : R → R → Prop
  wf : WellFounded lt
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  total : ∀ x y, stamp x = stamp y ∨ lt (stamp x) (stamp y) ∨ lt (stamp y) (stamp x)
  same : ∀ {x y}, stamp x = stamp y → raw x = raw y
  parent : α → Option α
  K : Nat
  d : Nat
  h : Nat

abbrev Machine (α : Type) := Pool α → Batch α → Plan α

variable {α : Type} {p q : Pool α} {C D : Batch α} {a b n m : Nat}
  {x y : α} {A : Arena α} {L R : Plan α}

def Pool.within (n : Nat) (p : Pool α) := ∀ x, p x ≤ n

def front (n : Nat) (p : Pool α) : Pool α := fun x => if p x ≤ n then p x else 0
def back (n : Nat) (p : Pool α) : Pool α := fun x => p x - n

def combine (n : Nat) (p q : Pool α) : Pool α :=
  fun x => if p x > 0 then p x else if q x > 0 then n + q x else 0

def Apart (p q : Pool α) := ∀ x, p x > 0 → q x > 0 → False

theorem front_combine (hp : Pool.within n p) :
    front n (combine n p q) = p := by
  funext x
  have := hp x
  unfold front combine
  (repeat' split) <;> omega

theorem back_combine (hp : Pool.within n p) (dis : Apart p q) :
    back n (combine n p q) = q := by
  funext x
  have := hp x
  have hd : ¬ (p x > 0 ∧ q x > 0) := fun h => dis x h.1 h.2
  unfold back combine
  (repeat' split) <;> omega

theorem combine_left (h : p x > 0) : combine n p q x = p x := by simp [combine,h]

theorem combine_right (dis : Apart p q) (h : q x > 0) :
    combine n p q x = n + q x := by
  simp [combine,h,show ¬ p x > 0 from fun hp => dis x hp h]

namespace Arena

def width (A : Arena α) (C : Batch α) (n : Nat) :=
  ∃ xs : List Nat, xs.length ≤ n ∧ ∀ x, C x → A.state x ∈ xs

theorem width.mono (hw : A.width C n) (sub : ∀ x, D x → C x) : A.width D n := by
  obtain ⟨xs,le,incl⟩ := hw
  exact ⟨xs,le,fun x hx => incl x (sub x hx)⟩

theorem width.smaller (hw : A.width C (n+1)) (sub : ∀ x, D x → C x)
    (hx : C x) (missing : ∀ y, D y → A.state y ≠ A.state x) : A.width D n := by
  obtain ⟨xs,le,incl⟩ := hw
  have len := List.length_erase_of_mem (incl x hx)
  exact ⟨xs.erase (A.state x),by omega, fun y hy =>
    (List.mem_erase_of_ne (missing y hy)).mpr (incl _ (sub y hy))⟩

def better (A : Arena α) (v : Nat) (x y : α) :=
  Routes A.K v A.d (A.raw x) (A.raw y)

theorem better.ordered : A.better a x y ∨ A.better a y x := by
  rcases Nat.le_total (A.raw x) (A.raw y) with h|h
  · exact .inr (fun _ _ hle => Nat.le_trans h hle)
  exact .inl (fun _ _ hle => Nat.le_trans h hle)

theorem better.trans {z : α} (h : A.better a x y) (i : A.better a y z) :
    A.better a x z := Routes.trans h i

theorem better.relax (h : A.better a x y) (i : a ≤ b) : A.better b x y :=
  Routes.relax h i

structure Good (A : Arena α) (C : Batch α) (n v : Nat) (L : Plan α) : Prop where
  cap : Pool.within n L.pool
  selected : ∀ x, L.pool x > 0 → C x
  unique : ∀ x y, L.pool x > 0 → L.pool x = L.pool y → A.state x = A.state y → x = y
  live : ∀ x, C x → L.pool (L.go x) > 0
  state : ∀ x, C x → A.state (L.go x) = A.state x
  compare : ∀ x, C x → A.better v x (L.go x)
  fixed : ∀ x, L.pool x > 0 → L.go x = x

def Valid (A : Arena α) (w n v : Nat) (M : Machine α) :=
  ∀ p C, A.width C w → A.Good C n v (M p C)

theorem Good.apart (hl : A.Good C n a L) (hr : A.Good D m b R)
    (dis : ∀ x, C x → D x → False) : Apart L.pool R.pool :=
  fun x hx hy => dis x (hl.selected x hx) (hr.selected x hy)

/-- Combine disjoint pools. Routing is a separate choice, permitting
an initial diversion before delegating the final comparison. -/
theorem merge_good {E : Batch α} {v : Nat} {go : α → α}
    (hl : A.Good C n a L) (hr : A.Good D m b R)
    (sl : ∀ x, C x → E x) (sr : ∀ x, D x → E x)
    (_dis : Apart L.pool R.pool)
    (lands : ∀ x, E x → L.pool (go x) > 0 ∨ R.pool (go x) > 0)
    (state : ∀ x, E x → A.state (go x) = A.state x)
    (compare : ∀ x, E x → A.better v x (go x))
    (fixLeft : ∀ x, C x → go x = L.go x)
    (fixRight : ∀ x, D x → go x = R.go x) :
    A.Good E (n+m) v ⟨combine n L.pool R.pool,go⟩ := by
  constructor
  · intro x
    have := hl.cap x
    have := hr.cap x
    simp only [combine]
    (repeat' split) <;> omega
  · intro x hx
    by_cases h : L.pool x > 0
    · exact sl _ (hl.selected x h)
    apply sr
    apply hr.selected
    simp only [combine] at hx
    (repeat' split at hx) <;> omega
  · intro x y hx eq st
    have := hl.cap x
    have := hl.cap y
    simp only [combine] at hx eq
    by_cases xp : L.pool x > 0 <;> by_cases yp : L.pool y > 0
    · exact hl.unique x y xp (by simpa [xp,yp] using eq) st
    · (repeat' first | split at hx | split at eq) <;> omega
    · (repeat' first | split at hx | split at eq) <;> omega
    · apply hr.unique x y _ _ st <;> (repeat' first | split at hx | split at eq) <;> omega
  · intro x he
    have := lands x he
    simp only [combine]
    (repeat' split) <;> omega
  · exact state
  · exact compare
  · intro x hx
    by_cases h : L.pool x > 0
    · exact (fixLeft x (hl.selected x h)).trans (hl.fixed x h)
    have pos : R.pool x > 0 := by
      simp only [combine,ite_eq_right h] at hx
      split at hx <;> omega
    exact (fixRight x (hr.selected x pos)).trans (hr.fixed x pos)

theorem Good.weaken (g : A.Good C n a L) (le : n ≤ m) (hv : a ≤ b) :
    A.Good C m b L :=
  { g with cap := fun x => Nat.le_trans (g.cap x) le
           compare := fun x hx => (g.compare x hx).relax hv }

def has (A : Arena α) (C : Batch α) (s : Nat) := ∃ x, C x ∧ A.state x = s

theorem min_exists (hx : A.has C n) :
    ∃ x, C x ∧ A.state x = n ∧ ∀ y, C y → A.state y = n → A.raw x ≤ A.raw y := by
  obtain ⟨y,hy,hs⟩ := hx
  obtain ⟨_,⟨z,hz,sz,rfl⟩,low⟩ := least_nat
    (p := fun v => ∃ a, C a ∧ A.state a = n ∧ A.raw a = v) ⟨_,y,hy,hs,rfl⟩
  exact ⟨z,hz,sz,fun a ha sa => low _ ⟨a,ha,sa,rfl⟩⟩

def best (A : Arena α) (C : Batch α) (x : α) : α :=
  if h : A.has C (A.state x) then choose (min_exists h) else x

theorem best_spec (hx : A.has C (A.state x)) :
    C (A.best C x) ∧ A.state (A.best C x) = A.state x ∧
    ∀ y, C y → A.state y = A.state x → A.better a y (A.best C x) := by
  unfold best
  rw [dite_eq_left hx]
  obtain ⟨hc,hs,hmin⟩ := choose_spec (min_exists hx)
  exact ⟨hc,hs,fun y hy sy _ _ hle => Nat.le_trans (hmin y hy sy) hle⟩

theorem best_eq (hx : A.has C (A.state x)) (he : A.state x = A.state y) :
    A.best C x = A.best C y := by
  unfold best
  rw [dite_eq_left hx,dite_eq_left (show A.has C (A.state y) by rwa [← he])]
  congr
  rw [he]

def simple (A : Arena α) (C : Batch α) : Plan α :=
  ⟨fun x => if C x ∧ A.best C x = x then 1 else 0,A.best C⟩

theorem simple_good (A : Arena α) (C : Batch α) (a : Nat) :
    A.Good C 1 a (A.simple C) := by
  have act (x : α) : (A.simple C).pool x > 0 ↔ C x ∧ A.best C x = x := by
    simp only [simple]; split <;> simp_all
  have present (x : α) (h : C x) : A.has C (A.state x) := ⟨x,h,rfl⟩
  constructor
  · intro x
    simp only [simple]
    split <;> omega
  · exact fun x hx => ((act x).mp hx).1
  · intro x y hx eq he
    have ax := (act x).mp hx
    have ay := (act y).mp (eq ▸ hx)
    exact ax.2.symm.trans ((best_eq (present x ax.1) he).trans ay.2)
  · intro x hx
    obtain ⟨hc,he,_⟩ := best_spec (a := a) (present x hx)
    exact (act _).mpr ⟨hc,best_eq (present _ hc) he⟩
  · exact fun x hx => (best_spec (a := a) (present x hx)).2.1
  · exact fun x hx => (best_spec (present x hx)).2.2 x hx rfl
  · exact fun x hx => ((act x).mp hx).2

end Arena
end
end Index.Selection
