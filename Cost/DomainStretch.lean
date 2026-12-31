import Cost.DomainObserve

/-! Reading a tree at the ends of fixed positive length paths.
Each physical priority belongs to exactly one departing path, apart
from the finite access path. -/
namespace Index.Domain
open Factor Challenge
open Factor.Odd (pref pref_succ)

structure Stretch where
  cut : Nat → Nat
  step : ∀ i, cut i < cut (i+1)

namespace Stretch
variable (s : Stretch)

theorem mono {i j : Nat} (h : i ≤ j) : s.cut i ≤ s.cut j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (s.step _))

theorem lt {i j : Nat} (h : i < j) : s.cut i < s.cut j :=
  Nat.lt_of_lt_of_le (s.step _) (s.mono h)

theorem big (i : Nat) : i ≤ s.cut i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.lt_of_le_of_lt ih (s.step i)

theorem locate {n : Nat} (h : s.cut 0 ≤ n) : ∃ i, s.cut i ≤ n ∧ n < s.cut (i+1) := by
  suffices ∀ j, n < s.cut j → ∃ i, s.cut i ≤ n ∧ n < s.cut (i+1) from
    this (n+1) (s.big _)
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro lt
    exact if le : s.cut j ≤ n then ⟨j,le,lt⟩ else ih (by omega)

variable {s} {f g : Nat → Nat}
def Records (s : Stretch) (f g : Nat → Nat) :=
  ∀ i, Peak f (s.cut i) (s.cut (i+1)) (g i)

theorem Records.fair (h : s.Records f g) : MaxEven f ↔ MaxEven g := by
  constructor
  · rintro ⟨e,par,often,N,tail⟩
    have bound (i : Nat) (hi : N ≤ i) : g i ≤ e := by
      obtain ⟨a,ha,_,eq⟩ := (h i).1
      rw [← eq]
      exact tail a (Nat.le_trans hi (Nat.le_trans (s.big _) ha))
    refine ⟨e,par,?_,N,bound⟩
    intro n
    obtain ⟨a,ha,hit⟩ := often (s.cut (N+n))
    obtain ⟨i,l,r⟩ := s.locate (Nat.le_trans (s.mono (Nat.zero_le _)) ha)
    have low : N+n ≤ i := Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans (s.mono lt) ha) r
    exact ⟨i,by omega,Nat.le_antisymm (bound i (by omega)) (hit ▸ (h i).2 a l r)⟩
  · rintro ⟨e,par,often,N,tail⟩
    refine ⟨e,par,?_,s.cut N,?_⟩
    · intro n
      obtain ⟨i,hi,hit⟩ := often n
      obtain ⟨a,ha,_,eq⟩ := (h i).1
      exact ⟨a,Nat.le_trans hi (Nat.le_trans (s.big _) ha),eq.trans hit⟩
    · intro a ha
      obtain ⟨i,l,r⟩ := s.locate (Nat.le_trans (s.mono (Nat.zero_le _)) ha)
      have low : N ≤ i := Nat.le_of_not_gt fun lt =>
        Nat.not_lt_of_ge (Nat.le_trans (s.mono lt) ha) r
      exact Nat.le_trans ((h i).2 a l r) (tail _ low)
end Stretch

structure Route where
  access : Addr
  swap : Bool
  rest : Bool → Addr

namespace Route
variable (R : Route)

def path (d : Bool) := (d != R.swap) :: R.rest d
def atNode (u : Addr) := u.foldl (fun a d => a ++ R.path d) R.access

theorem child (u : Addr) (d : Bool) :
    R.atNode (u++[d]) = R.atNode u ++ R.path d := by simp [atNode,List.foldl_append]

def cuts (δ : Word.Ray) : Stretch where
  cut i := (R.atNode (pref δ i)).length
  step i := by simp [pref_succ,child,path]

end Route
end Index.Domain
