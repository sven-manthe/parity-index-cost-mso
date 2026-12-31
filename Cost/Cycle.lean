import Cost.Regular

/-! The public counter for matching rows. Every address has a record,
even on unused cones. On a live branch an overflow cannot continue. -/
namespace Cost.Row
open Index.Round Digits

theorem Live.uncons {α : Type} {T : Tree α} {r : Addr} {e : Mark}
    (h : Live T (r ++ [e])) : Live T r ∧ Valid T r e ∧ ¬ T.stop r e := by
  generalize eq : r ++ [e] = t at h
  cases h with
  | root => simp at eq
  | next h v ns =>
    have pair := List.append_inj eq (by simpa using congrArg (fun l => l.length) eq)
    simp only [List.cons.injEq] at pair
    obtain ⟨rfl,rfl,_⟩ := pair
    exact ⟨h,v,ns⟩

namespace Cycle

variable {α : Type} (n : Nat) (bot top : Nat → Nat → α)
open Classical in
noncomputable def update (p : Word) (e : Mark) : Word :=
  if e.slot < n then
    if e.yes then
      if h : ∃ i, Pivot n p e.slot i then inc p h.choose else p
    else clear p (e.slot-1)
  else p

noncomputable def record (r : Addr) := r.foldl (update n) (fun _ => 0)

noncomputable def tree : Tree α where
  len := fun _ => n
  bot := fun r => bot r.length
  top := fun r => top r.length
  flag := fun r h => decide (h+1 < n ∧ n ≤ record n r (h+1) + 1)
  stop := fun r e => e.yes = true ∧ ¬ ∃ i, Pivot n (record n r) e.slot i

theorem snoc (r : Addr) (e : Mark) :
    record n (r ++ [e]) = update n (record n r) e := by
  simp [record]

theorem yes (r : Addr) (h i : Nat) (lt : h < n)
    (pivot : Pivot n (record n r) h i) :
    record n (r ++ [⟨true,h⟩]) = inc (record n r) i := by
  have ex : ∃ j, Pivot n (record n r) h j := ⟨i,pivot⟩
  have eq : ex.choose = i :=
    Nat.le_antisymm (pivot.2.2 _ ex.choose_spec.1 ex.choose_spec.2.1)
      (ex.choose_spec.2.2 _ pivot.1 pivot.2.1)
  simp [snoc,update,lt,ex,eq]

theorem flag (r : Addr) (h : Nat) (lt : h+1 < n) :
    ((tree n bot top).flag r h = false ↔ record n r (h+1)+1 < n) := by
  simp [tree,lt]

theorem bounded (hn : 1 ≤ n) (r : Addr) (j : Nat) :
    record n r j < n ∧ (n ≤ j → record n r j = 0) := by
  suffices all : ∀ l : Addr, ∀ p : Word, (p j < n ∧ (n ≤ j → p j = 0)) →
      (l.foldl (update n) p j < n ∧ (n ≤ j → l.foldl (update n) p j = 0)) from
    all r _ ⟨hn,fun _ => rfl⟩
  intro l
  induction l with
  | nil => exact fun _ h => h
  | cons e l ih =>
    intro p hp
    apply ih
    unfold update
    split
    · split
      · split
        · rename_i h
          have := h.choose_spec.1
          have := h.choose_spec.2.1
          simp only [inc]
          split
          · exact hp
          split
          · subst j
            exact ⟨by assumption,by omega⟩
          · exact ⟨hn,fun _ => rfl⟩
        · exact hp
      · simp only [clear]
        split
        · exact hp
        · exact ⟨hn,fun _ => rfl⟩
    · exact hp

noncomputable def witness (hn : 1 ≤ n)
    (matching : ∀ i j, j < n → top i j = bot (i+1) j) : Public (tree n bot top) n where
  word := record n
  init := rfl
  width _ _ := rfl
  bound r _ j _ := (bounded n hn r j).1
  flag r _ := flag n bot top r
  stop r h _ _ := by simp [tree]
  no r h _ _ lt := by simp [snoc,update,lt]
  yes r h i _ := yes n r h i
  matching r e _ _ _ j hj := by simpa [tree] using matching r.length j hj


theorem stop_unit (r : Addr) (e : Mark) (lt : e.slot < n)
    (stop : (tree n bot top).stop r e) :
    e.yes = true ∧ Effective (tree n bot top) r e 1 := by
  obtain ⟨yes,no⟩ := stop
  refine ⟨yes,?_⟩
  simp only [Effective,yes,↓reduceIte]
  refine ⟨Nat.le_refl _,.inl trivial,?_⟩
  intro j hj unflagged
  have small := (flag n bot top r j (by omega)).mp unflagged
  obtain ⟨i,⟨le,small'⟩,greatest⟩ := greatest_nat
    (p := fun i => i ≤ e.slot ∧ record n r i + 1 < n)
    ⟨j+1,hj,small⟩ (b := e.slot) (fun i h => h.1)
  exact False.elim (no ⟨i,le,small',fun k l m => greatest k ⟨l,m⟩⟩)

theorem first (r : Addr) (e : Mark) (lt : e.slot < n)
    (ns : ¬ (tree n bot top).stop r e) :
    record n r 0 ≤ record n (r ++ [e]) 0 ∧
    (e.yes = true → Effective (tree n bot top) r e 1 →
      record n r 0 < record n (r ++ [e]) 0) := by
  obtain ⟨y,h⟩ := e
  cases y with
  | false => simp [snoc,update,clear,show h < n from lt]
  | true =>
    obtain ⟨i,pi⟩ : ∃ i, Pivot n (record n r) h i :=
      Classical.byContradiction (fun no => ns ⟨rfl,no⟩)
    rw [yes n r h i lt pi]
    cases i with
    | zero => simp [inc]
    | succ i =>
      refine ⟨by simp [inc],fun _ eff => ?_⟩
      have le : i+1 ≤ h := pi.1
      have uf := (flag n bot top r i (Nat.lt_of_le_of_lt le lt)).mpr pi.2.1
      simp only [Effective,↓reduceIte] at eff
      have := eff.2.2 i le uf
      omega

theorem guard (hn : 1 ≤ n) : Guard (tree n bot top) := by
  refine ⟨fun _ _ => hn,fun r e _ v => stop_unit n bot top r e v.1,?_⟩
  intro r e live valid branch
  let f i := record n (r i) 0
  have step (i : Nat) : f i ≤ f (i+1) ∧
      ((e i).yes = true → Effective (tree n bot top) (r i) (e i) 1 → f i < f (i+1)) := by
    have next := live (i+1)
    rw [branch] at next
    unfold f
    rw [branch]
    exact first n bot top _ _ (valid i).1 (Live.uncons next).2.2
  obtain ⟨k,⟨m,hm⟩,maximal⟩ := greatest_nat (p := fun k => ∃ i, f i = k)
    ⟨_,0,rfl⟩ (b := n) (by rintro _ ⟨i,rfl⟩; exact Nat.le_of_lt (bounded n hn (r i) 0).1)
  refine ⟨m,?_⟩
  rintro i hi ⟨y,unit⟩
  have ge : k ≤ f i := by
    clear y unit
    induction hi with
    | refl => exact Nat.le_of_eq hm.symm
    | step _ ih => exact Nat.le_trans ih (step _).1
  exact Nat.not_lt_of_ge (maximal _ ⟨i+1,rfl⟩) (Nat.lt_of_le_of_lt ge ((step i).2 y unit))


theorem periodic {β : Type} {s : Nat → β} (hn : 1 ≤ n) (per : ∀ i, s (i+n) = s i)
    (j : Nat) : s j = s (j % n) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < n
    · rw [Nat.mod_eq_of_lt h]
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),← ih (j-n) (by omega)]
    have := per (j-n)
    rwa [Nat.sub_add_cancel (by omega : n ≤ j)] at this

theorem regular_period (hn : 1 ≤ n) (m : Nat) (hm : 1 ≤ m) (bp : ∀ i, bot (i+m) = bot i)
    (tp : ∀ i, top (i+m) = top i) :
    Regular (tree n bot top) (fun r => decide (r.length % m = 0)) := by
  let phase (r : Addr) : Fin m := ⟨r.length % m,Nat.mod_lt _ hm⟩
  let digits (r : Addr) (j : Fin n) : Fin n := ⟨record n r j,(bounded n hn r j).1⟩
  refine ⟨Fin m × (Fin n → Fin n),
    (Index.Listing.fin m).prod (.arr n (.fin n)),fun r => (phase r,digits r),?_⟩
  intro r t eq
  have pe : r.length % m = t.length % m := congrArg (fun x => x.1.val) eq
  have recEq : record n r = record n t := by
    funext j
    by_cases lt : j < n
    · exact congrArg (fun x => (x.2 ⟨j,lt⟩).val) eq
    · rw [(bounded n hn r j).2 (by omega), (bounded n hn t j).2 (by omega)]
  refine ⟨rfl,?_,?_,?_,?_,by simp only [pe],?_⟩
  · simp only [tree]
    rw [periodic m hm bp r.length,pe,← periodic m hm bp t.length]
  · simp only [tree]
    rw [periodic m hm tp r.length,pe,← periodic m hm tp t.length]
  · simp [tree,recEq]
  · simp [tree,recEq]
  · intro e
    apply Prod.ext
    · apply Fin.ext
      simp only [phase,List.length_append,List.length_cons,List.length_nil]
      rw [Nat.add_mod,pe,← Nat.add_mod]
    · funext j
      apply Fin.ext
      simp [digits,snoc,recEq]

end Cycle

theorem cycle {α : Type} (n : Nat) (hn : 1 ≤ n) (bot top : Nat → Nat → α)
    (matchRows : ∀ i j, top i j = bot (i+1) j)
    (bp : ∀ i, bot (i+n) = bot i) (tp : ∀ i, top (i+n) = top i) :
    ∃ T : Tree α, Guard T ∧ Nonempty (Public T n) ∧
      (∀ r, T.bot r = bot r.length) ∧ (∀ r, T.top r = top r.length) ∧
      Regular T (fun r => decide (r.length % n = 0)) :=
  ⟨Cycle.tree n bot top,Cycle.guard n bot top hn,⟨Cycle.witness n bot top hn (fun i j _ => matchRows i j)⟩,
    fun _ => rfl,fun _ => rfl,Cycle.regular_period n bot top hn n hn bp tp⟩

end Cost.Row
