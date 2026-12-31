import Cost.MachineScan

/-! A four-bit scanner for the clock markers and bottom activity. -/
namespace Cost.Machine
open Index
variable {α : Type}

abbrev Pair (α : Type) := (α × Bool) × (α × Bool)
def zip (u v : Track α) (h : Nat) : Pair α := (u h,v h)

namespace Clock
variable (active : α → Bool) (res : Bool)

abbrev State := Bool × Bool × Bool × Bool

/-- The state stores freshness, whether the bottom marker was seen,
the most recent bottom bit and the result of earlier checks. -/
def check (fresh had prev : Bool) (a : Pair α) :=
  (!fresh || active a.1.1) &&
  (!had || (!res && !a.1.2)) &&
  decide (a.2.2 = if res then fresh else prev)

def scanner : Scanner (Pair α) where
  S := State
  states := .prod .bool (.prod .bool (.prod .bool .bool))
  eq := inferInstance
  init := (true,false,false,true)
  step := fun (fresh,had,prev,ok) a =>
    (false,had || a.1.2,a.1.2,ok && check active res fresh had prev a)
  final := fun (_,had,prev,ok) => ok && had && decide (prev = res)

def seen (u : Track α) : Nat → Bool
  | 0 => false
  | i+1 => seen u i || (u i).2

def last (u : Track α) : Nat → Bool
  | 0 => false
  | i+1 => (u i).2

variable (u v : Track α)

def valid (h : Nat) :=
  check active res (decide (h = 0)) (seen u h) (last u h) (zip u v h) = true

theorem seen_iff (L : Nat) :
    seen u L = true ↔ ∃ h < L, (u h).2 = true := by
  induction L with
  | zero => simp [seen]
  | succ L ih => rw [seen,Bool.or_eq_true,ih,Nat.exists_lt_succ_right]

theorem valid_iff (h : Nat) :
    valid active res u v h ↔
      (h = 0 → active (u h).1 = true) ∧
      (seen u h = true → res = false ∧ (u h).2 = false) ∧
      (v h).2 = if res then decide (h = 0) else last u h := by
  unfold valid check zip
  cases h <;> cases seen u _ <;> simp [and_assoc]

theorem scan (L : Nat) :
    ∃ ok, (scanner active res).scan (zip u v) L =
      (decide (L = 0),seen u L,last u L,ok) ∧
      (ok = true ↔ ∀ i < L, valid active res u v i) := by
  induction L with
  | zero => exact ⟨true,rfl,by simp⟩
  | succ L ih =>
    obtain ⟨ok,eq,good⟩ := ih
    rw [Scanner.scan,eq]
    refine ⟨ok && check active res (decide (L = 0)) (seen u L) (last u L) (zip u v L),rfl,?_⟩
    rw [Bool.and_eq_true,good,Nat.forall_lt_succ_right]
    rfl

theorem accepts (L : Nat) :
    (scanner active res).Accepts (zip u v) L ↔
      (∀ i < L, valid active res u v i) ∧ seen u L = true ∧ last u L = res := by
  obtain ⟨ok,eq,good⟩ := scan active res u v L
  rw [Scanner.Accepts,eq]
  change ((ok && seen u L) && decide (last u L = res)) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_eq_true,good,and_assoc,decide_eq_true_eq]

variable {u v active res} {h L : Nat}

theorem unique (good : ∀ i < L, valid active res u v i)
    (ih : h < L) (flag : (u h).2 = true) : Marker L u h := by
  refine ⟨ih,fun i il => ?_⟩
  rcases Nat.lt_trichotomy i h with lt|eq|gt
  · have f := (valid_iff _ _ _ _ _).mp (good h ih)
    have no : (u i).2 ≠ true := by
      intro hi
      have := (f.2.1 ((seen_iff _ _).mpr ⟨i,lt,hi⟩)).2
      simp [flag] at this
    simp [no,Nat.ne_of_lt lt]
  · simp [eq,flag]
  · have f := (valid_iff _ _ _ _ _).mp (good i il)
    have := (f.2.1 ((seen_iff _ _).mpr ⟨h,gt,flag⟩)).2
    simp [this,(Nat.ne_of_lt gt).symm]

theorem old_bit (bot : Marker L u h) (i : Nat) (il : i ≤ L) :
    last u i = decide (i = h+1) := by
  cases i with
  | zero => simp [last]
  | succ i => simp [last,bot.2 i il]

theorem markers (ok : (scanner active res).Accepts (zip u v) L) :
    active (u 0).1 = true ∧
    (res = true → Marker L u (L-1) ∧ Marker L v 0) ∧
    (res = false → ∃ h, Marker L u h ∧ Marker L v (h+1)) := by
  obtain ⟨good,s,p⟩ := (accepts ..).mp ok
  obtain ⟨h,hl,flag⟩ := (seen_iff ..).mp s
  have b := unique good hl flag
  rw [old_bit b _ (Nat.le_refl _)] at p
  refine ⟨((valid_iff ..).mp (good 0 (by omega))).1 rfl,?_,?_⟩
  · intro restart
    rw [restart] at good p
    have := of_decide_eq_true p
    rw [show L-1 = h by omega]
    exact ⟨b,by omega,fun i il => ((valid_iff ..).mp (good i il)).2.2⟩
  · intro normal
    rw [normal] at good p
    have : L ≠ h+1 := of_decide_eq_false p
    refine ⟨h,b,by omega,fun i il => ?_⟩
    rw [((valid_iff ..).mp (good i il)).2.2]
    exact old_bit b _ (Nat.le_of_lt il)

theorem accepts_of_markers (act : active (u 0).1 = true)
    (bot : Marker L u h) (idx : decide (L = h+1) = res)
    (top : Marker L v (if res then 0 else h+1)) :
    (scanner active res).Accepts (zip u v) L := by
  refine (accepts ..).mpr ⟨?_,(seen_iff ..).mpr ⟨h,bot.1,bot.at_pos⟩,
    (old_bit bot _ (Nat.le_refl _)).trans idx⟩
  intro i il
  refine (valid_iff ..).mpr ⟨by rintro rfl; exact act,?_,?_⟩
  · intro prior
    obtain ⟨j,ji,flag⟩ := (seen_iff ..).mp prior
    have := bot.unique (Nat.lt_trans ji il) flag
    rw [← idx,bot.2 _ il]
    simp [show L ≠ h+1 by omega,show i ≠ h by omega]
  · rw [top.2 _ il,old_bit bot _ (Nat.le_of_lt il)]
    cases res <;> rfl

theorem restart_iff (active : α → Bool) (u v : Track α) (L : Nat) :
    (scanner active true).Accepts (zip u v) L ↔
      active (u 0).1 = true ∧ Marker L u (L-1) ∧ Marker L v 0 := by
  refine ⟨fun ok => ⟨(markers ok).1,(markers ok).2.1 rfl⟩,?_⟩
  rintro ⟨act,b,t⟩
  have pos := t.1
  exact accepts_of_markers act b (by simp; omega) t

theorem ordinary_iff (active : α → Bool) (u v : Track α) (L : Nat) :
    (scanner active false).Accepts (zip u v) L ↔
      active (u 0).1 = true ∧ ∃ h, Marker L u h ∧ Marker L v (h+1) := by
  refine ⟨fun ok => ⟨(markers ok).1,(markers ok).2.2 rfl⟩,?_⟩
  rintro ⟨act,h,b,t⟩
  have pos := t.1
  exact accepts_of_markers act b (by simp; omega) t

end Clock
end Cost.Machine
