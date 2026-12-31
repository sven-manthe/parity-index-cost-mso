import Cost.MachineClock

/-! Initial-prefix scanners. A first tape may end before all x ones
have appeared. For a free second tape every unary prefix is allowed. -/
namespace Cost.Machine
open Index

def Paired (E : Inputs) (A : Scanner (Bool × Bool)) :=
  ∀ (w : Nat → Bool × Bool) L, A.Accepts w L ↔
    ∃ x j, E x j ∧ ∀ h < L, w h = (decide (h < x),decide (h < j))

namespace Unary

def fixed (x : Nat) : Scanner Bool where
  S := Fin (x+1) × Bool
  states := .prod (.fin _) .bool
  eq := inferInstance
  init := (⟨x,by omega⟩,true)
  step := fun (k,ok) a => (⟨k.val-1,by omega⟩,ok && decide (a = decide (0 < k.val)))
  final := Prod.snd

theorem fixed_iff (x : Nat) (w : Nat → Bool) (L : Nat) :
    (fixed x).Accepts w L ↔ ∀ h < L, w h = decide (h < x) := by
  have inv : ∃ ok, (fixed x).scan w L = (⟨x-L,by omega⟩,ok) ∧
      (ok = true ↔ ∀ h < L, w h = decide (h < x)) := by
    induction L with
    | zero => exact ⟨true,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨ok,eq,hi⟩ := ih
      rw [Scanner.scan,eq]
      refine ⟨ok && decide (w i = decide (0 < x-i)),?_,?_⟩
      · apply Prod.ext _ rfl
        apply Fin.ext
        change x-i-1 = x-(i+1)
        omega
      · rw [Bool.and_eq_true,hi,Nat.forall_lt_succ_right,decide_eq_true_eq,
          show decide (0 < x-i) = decide (i < x) by simp; omega]
  obtain ⟨ok,eq,h⟩ := inv
  rw [Scanner.Accepts,eq]
  exact h

def free : Scanner Bool where
  S := Bool × Bool
  states := .prod .bool .bool
  eq := inferInstance
  init := (true,true)
  step := fun (prev,ok) a => (a,ok && (!a || prev))
  final := Prod.snd

def prev (w : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => w i

theorem free_iff (w : Nat → Bool) (L : Nat) :
    free.Accepts w L ↔ ∃ j, ∀ h < L, w h = decide (h < j) := by
  have inv : ∃ ok, free.scan w L = (prev w L,ok) ∧
      (ok = true ↔ ∀ h < L, w h = true → prev w h = true) := by
    induction L with
    | zero => exact ⟨true,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨ok,eq,hi⟩ := ih
      rw [Scanner.scan,eq]
      refine ⟨ok && (!w i || prev w i),rfl,?_⟩
      rw [Bool.and_eq_true,hi,Nat.forall_lt_succ_right]
      cases w i <;> simp
  obtain ⟨ok,eq,h⟩ := inv
  rw [Scanner.Accepts,eq]
  change ok = true ↔ _
  rw [h]
  constructor
  · intro mono
    obtain ⟨j,hj,bound⟩ := Round.least_nat
      (p := fun j => j = L ∨ w j = false) ⟨L,.inl rfl⟩
    refine ⟨j,fun i il => ?_⟩
    by_cases ij : i < j
    · have : w i ≠ false := fun hz => Nat.not_le_of_lt ij (bound i (.inr hz))
      simp [ij,this]
    · have zeros (k : Nat) (jk : j ≤ k) (kl : k < L) : w k = false := by
        induction jk with
        | refl =>
          rcases hj with e|z
          · omega
          · exact z
        | step _ ih =>
          apply Bool.eq_false_iff.mpr
          intro hi
          exact Bool.eq_false_iff.mp (ih (by omega)) (mono _ kl hi)
      simp [ij,zeros i (by omega) il]
  · rintro ⟨j,bits⟩ (_|i) l one
    · rfl
    · rw [bits _ l] at one
      have := of_decide_eq_true one
      simp [prev,bits i (by omega),show i < j by omega]

def singles (x : Nat) : Scanner (Bool × Bool) :=
  ((fixed x).pull Prod.fst).both ((fixed 0).pull Prod.snd)

def fibers (x : Nat) : Scanner (Bool × Bool) :=
  ((fixed x).pull Prod.fst).both (free.pull Prod.snd)

theorem singles_iff (x : Nat) : Paired (singleton x) (singles x) := by
  intro w L
  rw [singles,Scanner.both_iff,Scanner.pull_iff,Scanner.pull_iff,fixed_iff,fixed_iff]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨x,0,⟨rfl,rfl⟩,fun i h => Prod.ext (a i h) (b i h)⟩
  · rintro ⟨_,_,⟨rfl,rfl⟩,eq⟩
    exact ⟨fun i h => congrArg Prod.fst (eq i h),fun i h => congrArg Prod.snd (eq i h)⟩

theorem fibers_iff (x : Nat) : Paired (fiber x) (fibers x) := by
  intro w L
  rw [fibers,Scanner.both_iff,Scanner.pull_iff,Scanner.pull_iff,fixed_iff,free_iff]
  constructor
  · rintro ⟨a,j,b⟩
    exact ⟨x,j,rfl,fun i h => Prod.ext (a i h) (b i h)⟩
  · rintro ⟨_,j,rfl,eq⟩
    exact ⟨fun i h => congrArg Prod.fst (eq i h),j,fun i h => congrArg Prod.snd (eq i h)⟩

end Unary
end Cost.Machine
