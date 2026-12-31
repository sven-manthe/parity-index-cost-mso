import Cost.DomainCountTest
/-! An initial segment followed by blocks of a common positive length. -/
namespace Index.Domain.Count
open Factor Round

structure Clock where
  stem : Nat
  width : Nat
  pos : 0 < width

namespace Clock
variable (C : Clock)

abbrev Slot := Fin (C.stem + C.width)

def start (k : Nat) := C.stem + k*C.width

def block (i : Nat) := (i-C.stem) / C.width

def slot (i : Nat) : C.Slot :=
  ⟨if i < C.stem then i else C.stem + (i-C.stem)%C.width,by
    have := Nat.mod_lt (i-C.stem) C.pos
    split <;> omega⟩

theorem start_succ (k) : C.start (k+1) = C.start k + C.width := by
  simp [start,Nat.add_mul,Nat.add_assoc]

theorem start_large (k) : k ≤ C.start k :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ C.pos) (Nat.le_add_left _ _)

theorem slice (k r : Nat) (lt : r < C.width) :
    C.block (C.start k + r) = k ∧ (C.slot (C.start k + r)).val = C.stem + r := by
  have h : ¬C.stem + k*C.width + r < C.stem := by omega
  have sub : C.stem + k*C.width + r - C.stem = r + C.width*k := by rw [Nat.mul_comm]; omega
  simp [block,slot,start,h,sub,Nat.add_mul_div_left _ _ C.pos,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

theorem split (i : Nat) : i < C.stem ∨ ∃ k r, r < C.width ∧ i = C.start k + r := by
  by_cases h : i < C.stem
  · exact .inl h
  · have eq := Nat.mod_add_div (i-C.stem) C.width
    refine .inr ⟨C.block i,_,Nat.mod_lt (i-C.stem) C.pos,?_⟩
    unfold start block
    rw [Nat.mul_comm]; omega

end Clock
end Index.Domain.Count
