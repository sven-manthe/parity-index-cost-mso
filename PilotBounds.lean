import PilotTypes

/-! Primitive recursive majorants. Intermediate dimensions need
not be computable exactly to justify bounded search. -/
namespace Pilot.Finite
open Index Index.Factor.Optimized
variable {X : Type 1} {e : X → Store} {n : Nat} {f g h : X → Nat}

def Major (e : X → Store) (n : Nat) (f : X → Nat) :=
  ∃ g, Builds e n g ∧ ∀ x, f x ≤ g x

theorem major (a : Builds e n f) : Major e n f := ⟨_,a,fun _ => Nat.le_refl _⟩

namespace Major

theorem mono (a : Major e n f) (p : ∀ x, g x ≤ f x) : Major e n g := by
  obtain ⟨v,j,l⟩ := a
  exact ⟨v,j,fun i => Nat.le_trans (p i) (l i)⟩

theorem add (a : Major e n f) (b : Major e n g) : Major e n (fun x => f x + g x) := by
  obtain ⟨_,u,i⟩ := a
  obtain ⟨_,v,j⟩ := b
  exact ⟨_,u.add v,fun x => Nat.add_le_add (i x) (j x)⟩

theorem mul (a : Major e n f) (b : Major e n g) : Major e n (fun x => f x * g x) := by
  obtain ⟨_,u,i⟩ := a
  obtain ⟨_,v,j⟩ := b
  exact ⟨_,u.mul v,fun x => Nat.mul_le_mul (i x) (j x)⟩

theorem pow (a : Major e n f) (b : Major e n g) : Major e n (fun x => f x ^ g x) := by
  obtain ⟨_,u,i⟩ := a
  obtain ⟨_,v,j⟩ := b
  exact ⟨_,u.succ.pow v,fun x => Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ_of_le (i x)) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (j x))⟩

theorem succ (a : Major e n f) : Major e n (fun x => f x + 1) :=
  a.add (major (constant 1))

private theorem sum_bound (u : Nat → Nat) {i j : Nat} (hi : i < j) : u i ≤ total u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [total]
    by_cases h : i = j
    · exact h ▸ Nat.le_add_left _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem ternary (F : Nat → Nat → Nat → Nat)
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} {i j k : Y → Nat},
      Builds d m i → Builds d m j → Builds d m k → Builds d m (fun y => F (i y) (j y) (k y)))
    (a : Major e n f) (b : Major e n g) (c : Major e n h) :
    Major e n (fun x => F (f x) (g x) (h x)) := by
  obtain ⟨R,r,le⟩ := a
  obtain ⟨S,s,ls⟩ := b
  obtain ⟨T,t,lt⟩ := c
  let J (x : X) (k i : Nat) := total (fun j => F i j k) (S x + 1)
  let K (x : X) (k : Nat) := total (J x k) (R x + 1)
  refine ⟨_,summation K t.succ ?_,?_⟩
  · intro k hk
    apply summation _ (r.succ.lift hk)
    intro l hl
    apply summation _ ((s.succ.lift hk).lift hl)
    intro z hz
    exact step ((idx _ _ l).lift hz) (idx _ _ z) (((idx e n k).lift hl).lift hz)
  intro x
  exact Nat.le_trans (sum_bound (fun j => F (f x) j (h x)) (Nat.lt_succ_of_le (ls x)))
    (Nat.le_trans (sum_bound (J x (h x)) (Nat.lt_succ_of_le (le x)))
      (sum_bound (K x) (Nat.lt_succ_of_le (lt x))))

end Major
end Pilot.Finite
