import Cost.GuardClean
import Cost.GuardProbe

/-! A direction and one cut bit per node suffice. A local error,
a successful cut, or infinitely many unit marks make the path
monitor accepting. The direction is common to both private copies. -/
namespace Cost.Projection.Guard
open Index Index.Round Index.Factor
open Cost.Machine.Shape Cost.Row.Binary

abbrev Advice := Bool × Bool
def advice : Listing Advice := Listing.bool.prod .bool

structure State where
  mode : Mode
  error : Bool
  cut : Bool
  spoiled : Bool
deriving DecidableEq

def states : Listing State :=
  let all := modes.prod (Listing.bool.prod (Listing.bool.prod .bool))
  ⟨all.elems.map (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩),by
    rintro ⟨m,e,c,s⟩
    exact List.mem_map.mpr ⟨(m,e,c,s),all.covers _,rfl⟩⟩

abbrev probe (α : Type) : Probe (Symbol α × Advice) where
  Q := State
  eq := inferInstance
  states := states
  init := ⟨.start,false,false,false⟩
  dir x := x.2.1
  next q x :=
    ⟨advance q.mode x.1 x.2.1,
     q.error || !(good q.mode x.1),
     q.cut || x.2.2,
     q.spoiled || (q.cut && barred x.1)⟩
  hit q x := q.error || (q.cut && !q.spoiled) || unitYes x.1

def arena (α : Type) := (probe α).arena

variable {α : Type} (t : Full α) (D : Address → Advice)
abbrev joint (u : Address) := (t u,D u)
abbrev path := (probe α).walk (joint t D)
abbrev ray (i : Nat) := (D (path t D i)).1
abbrev state (i : Nat) : State := (probe α).run (joint t D) i
abbrev freq := Often (fun i => (probe α).seen (joint t D) i = true)

theorem at_ray (i) : path t D i = Odd.pref (ray t D) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Odd.pref_succ,← ih]; rfl

theorem mode_at (i) : (state t D i).mode = phase t (path t D i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change advance (state t D i).mode (t (path t D i)) (ray t D i) =
      phase t (path t D i ++ [ray t D i])
    rw [advance_phase,ih]

theorem error_step (i) : (state t D (i+1)).error =
    ((state t D i).error || !good (phase t (path t D i)) (t (path t D i))) := by
  rw [← mode_at]; rfl

theorem cut_step (i) : (state t D (i+1)).cut =
    ((state t D i).cut || (D (path t D i)).2) := rfl

theorem spoil_step (i) : (state t D (i+1)).spoiled =
    ((state t D i).spoiled || ((state t D i).cut && barred (t (path t D i)))) := rfl

theorem cut_after {i j} (cut : (state t D i).cut = true) (le : i ≤ j) :
    (state t D j).cut = true := by
  induction le with
  | refl => exact cut
  | step _ ih => rw [cut_step,ih]; rfl

theorem hits (i) : (probe α).seen (joint t D) i = true ↔
    (state t D i).error = true ∨
    ((state t D i).cut = true ∧ (state t D i).spoiled = false) ∨
    unitYes (t (path t D i)) = true := by
  change ((state t D i).error || ((state t D i).cut && !(state t D i).spoiled) ||
    unitYes (t (path t D i))) = true ↔ _
  simp [or_assoc]

theorem quiet (st : structural.Accepts t) (clean : Clean t (ray t D)) : ¬ freq t D := by
  intro o
  have valid (i) : (state t D i).error = false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h : good (phase t (path t D i)) (t (path t D i)) = true := st _
      rw [error_step,ih,h]; rfl
  obtain ⟨n,tail⟩ := clean.2
  have cuts (m) : ∃ i ≥ m, (state t D i).cut = true ∧ (state t D i).spoiled = false := by
    obtain ⟨i,hi,yes⟩ := o (n+m)
    have no := tail i (by omega)
    dsimp only at no
    rw [← at_ray] at no
    rw [hits,valid,no] at yes
    exact ⟨i,by omega,by simpa using yes⟩
  obtain ⟨i,_,cut,_⟩ := cuts 0
  obtain ⟨j,hj,b⟩ := clean.1 i
  change barred (t (Odd.pref (ray t D) j)) = true at b
  rw [← at_ray] at b
  obtain ⟨k,hk,_,un⟩ := cuts (j+1)
  have late (k) (hk : j+1 ≤ k) : (state t D k).spoiled = true := by
    induction hk with
    | refl => simp [spoil_step,cut_after t D cut hj,b]
    | step _ ih => rw [spoil_step,ih]; rfl
  exact Bool.false_ne_true (un.symm.trans (late k hk))

def choose (δ : Nat → Bool) (c : Nat → Bool) (u : Address) : Advice := (δ u.length,c u.length)

theorem chosen (δ c : Nat → Bool) (i) : path t (choose δ c) i = Odd.pref δ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change path t (choose δ c) i ++ [δ (path t (choose δ c) i).length] = _
    rw [ih,Odd.pref_succ]; simp

theorem error_freq {u : Address} (h : good (phase t u) (t u) ≠ true) :
    ∃ D, freq t D := by
  obtain ⟨δ,pref⟩ := Code.address_ray u
  let D := choose δ (fun _ => false)
  have atU : path t D u.length = u := (chosen ..).trans pref
  have head : (state t D (u.length+1)).error = true := by
    simp [error_step,atU,h]
  refine ⟨D,fun i => ⟨u.length+1+i,by omega,(hits t D _).mpr (.inl ?_)⟩⟩
  induction i with
  | zero => exact head
  | succ i ih => rw [← Nat.add_assoc,error_step,ih]; rfl

theorem cut_freq {δ : Nat → Bool} (h : ¬ Often (fun i => barred (t (Odd.pref δ i)) = true)) :
    ∃ D, freq t D := by
  obtain ⟨n,none⟩ := not_often h
  let D := choose δ (fun i => decide (i = n))
  have pin (i) : (D (path t D i)).2 = true ↔ i = n := by simp [D,chosen,choose]
  have cut : (state t D (n+1)).cut = true := by simp [cut_step,(pin n).mpr rfl]
  have later (i) (yes : (state t D i).cut = true) : n < i := by
    induction i with
    | zero => contradiction
    | succ i ih =>
      rw [cut_step,Bool.or_eq_true,pin] at yes
      rcases yes with h|h
      · exact Nat.lt_succ_of_lt (ih h)
      · omega
  have ok (i) : (state t D i).spoiled = false := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [spoil_step,ih]
      by_cases yes : (state t D i).cut = true
      · have clean := none i (Nat.le_of_lt (later i yes))
        simp [yes,D,chosen,clean]
      · simp [yes]
  exact ⟨D,fun i => ⟨n+1+i,by omega,(hits t D _).mpr
    (.inr (.inl ⟨cut_after t D cut (by omega),ok _⟩))⟩⟩

theorem dirty {δ} (h : ¬ Clean t δ) : ∃ D, freq t D := by
  by_cases bar : Often (fun i => barred (t (Odd.pref δ i)) = true)
  · let D := choose δ (fun _ => false)
    refine ⟨D,fun n => ?_⟩
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨bar,n,fun i hi => Bool.eq_false_iff.mpr (fun unit => ?_)⟩
    apply no
    refine ⟨i,hi,(hits t D i).mpr (.inr (.inr ?_))⟩
    rw [chosen]; exact unit
  exact cut_freq t bar

variable {t}
theorem win [Inhabited α] (bad : ¬ RawGuard t) :
    ∃ D : Address → Advice, Nonempty ((arena α).Plan (fun a => (t a,D a)) 0) := by
  have witness : ∃ D, freq t D := by
    apply Classical.byContradiction
    intro no
    apply bad
    exact (path_guard t).mpr ⟨fun u => Classical.byContradiction fun h => no (error_freq t (u := u) h),
      fun δ => Classical.byContradiction fun h => no (dirty t (δ := δ) h)⟩
  obtain ⟨D,f⟩ := witness
  exact ⟨D,(probe α).accepts _ f⟩

theorem lose [Inhabited α] (ok : RawGuard t) (D : Address → Advice) (b : Nat) :
    ¬ Nonempty ((arena α).Plan (fun a => (t a,D a)) b) := by
  rintro ⟨P⟩
  obtain ⟨st,h⟩ := (path_guard t).mp ok
  exact quiet t D st (h _) ((probe α).frequent _ P)

end Cost.Projection.Guard
