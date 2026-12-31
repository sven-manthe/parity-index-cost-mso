import Cost.MachineDecode
import Cost.Cycle

/-! Guards and the restart cost read on the full binary input.
A route follows a finite main chain segment and the chosen slot.
It may start at any round. No decoration or private moves occur in
the definition of these paths. -/
namespace Cost.Machine.Shape
open Index.Round Row Row.Binary

variable {α : Type} (t : Full α)

def IsRow (u : Address) := ∃ b, t u = .row b
def IsCell (u : Address) := ∃ b f a, t u = .cell b f a

structure Route (u : Nat → Address) (e : Nat → Mark) : Prop where
  rows : ∀ i, IsRow t (u i)
  inside : ∀ i, IsCell t (along (u i) (e i).slot)
  marks : ∀ i, ∃ b, t (markAt (u i) (e i)) = .mark (e i).yes b false
  path : ∀ i, u (i+1) = markAt (u i) (e i) ++ [false]

def NoUnits :=
  ∀ u e, Route t u e →
    Eventually (fun i => t (markAt (u i) (e i)) ≠ .mark true true false)

def Recurs :=
  ∀ u e, Route t u e → Often (fun i => t (u i) = .row true)

def RawGuard := structural.Accepts t ∧ Chains t ∧ NoUnits t ∧ Recurs t

variable {t} {T : Tree (α × Bool)} {restart : Addr → Bool} {r : Addr}
  {u : Address} {h : Nat} {e : Mark}

theorem address_row (live : Live T r) : node T (rowAt r) = .row r := by
  induction live with
  | root => rfl
  | @next r e _ valid ns ih =>
    have mark := via_slot (cell_slot (cell_at ih _ (Nat.le_of_lt valid.1)) valid.1) valid
    rw [rowAt_snoc,child_eq,markAt,slotAt,mark]
    simp [child,ns]

theorem row_of_encoded (row : IsRow (encode T restart) u) :
    ∃ r, node T u = .row r := by
  obtain ⟨b,h⟩ := row
  unfold encode at h
  generalize node T u = v at *; cases v with
  | row r => exact ⟨_,rfl⟩
  | cell =>
    rw [emit] at h
    split at h <;> contradiction
  | _ => contradiction

theorem overrun (atU : node T u = .row r) (gt : T.len r < h) :
    node T (along u h) = .pad := by
  induction h with
  | zero => omega
  | succ h ih =>
    rw [along_succ,child_eq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ gt) with lt|eq
    · rw [ih lt]; rfl
    · subst h
      rw [cell_at atU _ (Nat.le_refl _)]
      simp [child]

theorem inside_iff (atU : node T u = .row r) :
    IsCell (encode T restart) (along u h) ↔ h < T.len r := by
  rcases Nat.lt_trichotomy h (T.len r) with lt|eq|gt
  · simp [IsCell,encode,cell_at atU h (Nat.le_of_lt lt),emit,lt]
  · subst h
    simp [IsCell,encode,cell_at atU _ (Nat.le_refl _),emit]
  · simp [IsCell,encode,overrun atU gt,emit,Nat.not_lt_of_ge (Nat.le_of_lt gt)]

theorem address_mark (atU : node T u = .row r) (valid : Valid T r e) :
    node T (markAt u e) = .mark r e :=
  via_slot (cell_slot (cell_at atU _ (Nat.le_of_lt valid.1)) valid.1) valid

theorem mark_iff (atU : node T u = .row r) (inside : e.slot < T.len r) :
    (∃ b, encode T restart (markAt u e) = .mark e.yes b false) ↔
      Valid T r e ∧ ¬ T.stop r e := by
  by_cases valid : Valid T r e
  · simp [encode,address_mark atU valid,emit,valid]
  obtain ⟨y,h⟩ := e
  simp [Valid,inside] at valid
  obtain ⟨rfl,rfl⟩ := valid
  have slot := cell_slot (cell_at atU 0 (Nat.le_of_lt inside)) inside
  have pad : node T (markAt u ⟨false,0⟩) = .pad := by
    rw [markAt,slotAt,child_eq,slot]
    rfl
  simp [encode,pad,emit,Valid]

theorem unit_mark (atU : node T u = .row r) (valid : Valid T r e) (ns : ¬ T.stop r e) :
    encode T restart (markAt u e) = .mark true true false ↔
      e.yes = true ∧ Effective T r e 1 := by
  rw [encode,address_mark atU valid,emit,← unit_iff]
  simp [ns]

theorem route_of_live {r : Nat → Addr} {e : Nat → Mark}
    (live : ∀ i, Live T (r i)) (valid : ∀ i, Valid T (r i) (e i))
    (path : ∀ i, r (i+1) = r i ++ [e i]) :
    Route (encode T restart) (fun i => rowAt (r i)) e := by
  refine ⟨fun i => ⟨restart (r i),by simp [encode,address_row (live i),emit]⟩,
    fun i => (inside_iff (address_row (live i))).mpr (valid i).1,?_,?_⟩
  · intro i
    have next := live (i+1)
    rw [path] at next
    exact (mark_iff (address_row (live i)) (valid i).1).mpr
      ⟨valid i,(Live.uncons next).2.2⟩
  · intro i
    simp [path,rowAt_snoc]

theorem live_of_route {u : Nat → Address} {e : Nat → Mark}
    (path : Route (encode T restart) u e) :
    ∃ r : Nat → Addr, (∀ i, node T (u i) = .row (r i)) ∧ (∀ i, Live T (r i)) ∧
      (∀ i, Valid T (r i) (e i)) ∧ (∀ i, ¬ T.stop (r i) (e i)) ∧
      ∀ i, r (i+1) = r i ++ [e i] := by
  obtain ⟨r,row⟩ := Classical.axiomOfChoice (fun i => row_of_encoded (path.rows i))
  have ok (i) := (mark_iff (row i) ((inside_iff (row i)).mp (path.inside i))).mp (path.marks i)
  refine ⟨r,row,fun i => ?_,fun i => (ok i).1,fun i => (ok i).2,fun i => ?_⟩
  · have := reached T (u i)
    rw [row] at this
    exact this
  · have next := row (i+1)
    rw [path.path,child_eq,address_mark (row i) (ok i).1] at next
    simpa [child,(ok i).2] using next.symm

theorem raw_guard (T : Tree (α × Bool)) (restart : Addr → Bool) :
    RawGuard (encode T restart) ↔ Guarded T restart := by
  constructor
  · rintro ⟨st,_,units,recur⟩
    have loc := local_of_encoded st
    refine ⟨⟨loc.pos,loc.stop,?_⟩,?_⟩
    · intro r e live valid path
      obtain ⟨n,h⟩ := units _ _ (route_of_live live valid path)
      refine ⟨n,fun i hi yes => ?_⟩
      have next := live (i+1)
      rw [path] at next
      exact h i hi ((unit_mark (address_row (live i)) (valid i) (Live.uncons next).2.2).mpr yes)
    · intro r e live valid path n
      obtain ⟨i,hi,yes⟩ := recur _ _ (route_of_live live valid path) n
      exact ⟨i,hi,by simpa [encode,address_row (live i),emit] using yes⟩
  · intro gd
    refine ⟨encode_shape ⟨gd.guard.pos,gd.guard.stop⟩ _,encode_chains T restart,?_,?_⟩
    · intro u e path
      obtain ⟨r,row,live,valid,ns,step⟩ := live_of_route path
      obtain ⟨n,h⟩ := gd.guard.units r e live valid step
      exact ⟨n,fun i hi yes => h i hi ((unit_mark (row i) (valid i) (ns i)).mp yes)⟩
    · intro u e path n
      obtain ⟨r,row,live,valid,_,step⟩ := live_of_route path
      obtain ⟨i,hi,yes⟩ := gd.recurrent r e live valid step n
      exact ⟨i,hi,by simp [encode,row i,emit,yes]⟩

theorem inputs [Inhabited α] (A : Scans α) (t : Full α) :
    (safety A).Accepts t ∧ RawGuard t ↔
      ∃ (T : Tree (α × Bool)) (restart : Addr → Bool),
        Guarded T restart ∧ Reads A T restart ∧ t = encode T restart := by
  constructor
  · rintro ⟨ok,gd⟩
    obtain ⟨T,restart,_,scan,rfl⟩ := (safety_iff A t).mp ⟨ok,gd.2.1⟩
    exact ⟨T,restart,(raw_guard ..).mp gd,scan,rfl⟩
  · rintro ⟨T,restart,gd,scan,rfl⟩
    have loc : Local T := ⟨gd.guard.pos,gd.guard.stop⟩
    exact ⟨(encode_safety A loc restart).mpr scan,(raw_guard ..).mpr gd⟩

end Cost.Machine.Shape
