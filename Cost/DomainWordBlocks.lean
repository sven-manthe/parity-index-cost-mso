import Cost.DomainEncoding
import Cost.DomainCountSpine

/-! Positive-length blocks partition the natural numbers. The maximum
of each block preserves max-even acceptance, without a uniform bound
on block length. -/
namespace Index.Domain.Encoding.WordCode

structure Blocks where
  len : Nat → Nat
  pos : ∀ i, 0 < len i

namespace Blocks
variable (B : Blocks)

def start : Nat → Nat
  | 0 => 0
  | n+1 => start n + B.len n

def advance (x : Nat × Nat) :=
  if x.2+1 < B.len x.1 then (x.1,x.2+1) else (x.1+1,0)

def posAt : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 => B.advance (posAt i)

theorem posAt_lt (i : Nat) : (B.posAt i).2 < B.len (B.posAt i).1 := by
  cases i with
  | zero => exact B.pos 0
  | succ i =>
    rw [posAt,advance]
    split
    · assumption
    · exact B.pos _

theorem start_large (n : Nat) : n ≤ B.start n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [start]; have := B.pos n; omega

theorem start_mono {i j : Nat} (h : i ≤ j) : B.start i ≤ B.start j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [start]; omega

private theorem slot (n : Nat) (init : B.posAt (B.start n) = (n,0))
    (j : Nat) (lt : j < B.len n) : B.posAt (B.start n+j) = (n,j) := by
  induction j with
  | zero => exact init
  | succ j ih =>
    rw [← Nat.add_assoc,posAt,ih (by omega)]
    simp [advance,lt]

theorem posAt_start (n : Nat) : B.posAt (B.start n) = (n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := B.pos n
    rw [start,show B.start n+B.len n = B.start n+(B.len n-1)+1 by omega,
      posAt,B.slot n ih _ (by omega)]
    simp only [advance]
    split <;> first | rfl | omega

theorem posAt_slice (n j : Nat) (lt : j < B.len n) :
    B.posAt (B.start n+j) = (n,j) := B.slot n (B.posAt_start n) j lt

theorem split (i : Nat) : ∃ n j, j < B.len n ∧ i = B.start n+j := by
  induction i with
  | zero => exact ⟨0,0,B.pos 0,rfl⟩
  | succ i ih =>
    obtain ⟨n,j,h,rfl⟩ := ih
    by_cases next : j+1 < B.len n
    · exact ⟨n,j+1,next,rfl⟩
    · exact ⟨n+1,0,B.pos _,by rw [start]; omega⟩

def join {α : Type} (f : Nat → Nat → α) (i : Nat) :=
  f (B.posAt i).1 (B.posAt i).2

theorem slice {α : Type} (f : Nat → Nat → α) (n j : Nat) (lt : j < B.len n) :
    B.join f (B.start n+j) = f n j := by simp only [join,B.posAt_slice n j lt]

theorem root {α : Type} (f : Nat → Nat → α) (n : Nat) :
    B.join f (B.start n) = f n 0 := B.slice f n 0 (B.pos n)

theorem after {n j N : Nat} (lt : j < B.len n) (late : B.start N ≤ B.start n+j) :
    N ≤ n := by
  apply Nat.le_of_not_gt
  intro small
  have := B.start_mono (show n+1 ≤ N from small)
  rw [start] at this
  omega

theorem max_iff (p m : Nat → Nat)
    (bound : ∀ n j, j < B.len n → p (B.start n+j) ≤ m n)
    (hit : ∀ n, ∃ j, j < B.len n ∧ p (B.start n+j) = m n) :
    MaxEven p ↔ MaxEven m := by
  constructor
  · rintro ⟨e,par,often,N,upper⟩
    have le (n) (hn : N ≤ n) : m n ≤ e := by
      obtain ⟨j,_,eq⟩ := hit n
      rw [← eq]
      exact upper _ (by have := B.start_large n; omega)
    refine ⟨e,par,?_,N,le⟩
    intro k
    obtain ⟨i,hi,eq⟩ := often (B.start (max N k))
    obtain ⟨n,j,h,rfl⟩ := B.split i
    have := B.after h hi
    have := bound n j h
    have := le n (by omega)
    exact ⟨n,by omega,by omega⟩
  · rintro ⟨e,par,often,N,upper⟩
    refine ⟨e,par,?_,B.start N,?_⟩
    · intro k
      obtain ⟨n,hn,eq⟩ := often k
      obtain ⟨j,_,same⟩ := hit n
      exact ⟨_,by have := B.start_large n; omega,same.trans eq⟩
    · intro i hi
      obtain ⟨n,j,h,rfl⟩ := B.split i
      exact Nat.le_trans (bound n j h) (upper n (B.after h hi))

theorem repeat_iff (p m : Nat → Nat)
    (same : ∀ n j, j < B.len n → p (B.start n+j) = m n) :
    MaxEven p ↔ MaxEven m :=
  B.max_iff p m (fun n j h => Nat.le_of_eq (same n j h))
    (fun n => ⟨0,B.pos n,same n 0 (B.pos n)⟩)

end Blocks
end Index.Domain.Encoding.WordCode
