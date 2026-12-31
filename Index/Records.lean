import Index.Lineage

/-! Pairing finite slot numbers for the private memory. -/
namespace Index.Selection
variable {B : Nat}

def key (B outer inner : Nat) := outer * B + inner

theorem key_lt {r s t u : Nat} (hr : r < B) (ht : t < u) :
    key B t r < key B u s := by
  have hh := Nat.mul_le_mul_right B ht
  rw [Nat.succ_mul] at hh
  unfold key
  omega

theorem key_eq {r s t u : Nat} (hr : r < B) (hs : s < B) :
    key B t r = key B u s ↔ t = u ∧ r = s := by
  constructor
  · intro eq
    have same : t = u := by
      have hl : ¬t < u := fun h : t < u => Nat.ne_of_lt (key_lt (s := s) hr h) eq
      have hr' : ¬u < t := fun h : u < t => Nat.ne_of_lt (key_lt (s := r) hs h) eq.symm
      omega
    subst u
    exact ⟨rfl,Nat.add_left_cancel eq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end Index.Selection
