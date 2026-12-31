import Cost.UpperFair

namespace Cost.Upper
open Row
variable {α : Type} {T : Tree α} {m : Nat}

/-- Implement the least-route decoration using one private control value.
Each actual reply preserves the credit bound, and every infinite play
eventually has no resets. -/
noncomputable def privatePlan (guard : Guard T)
    (A : ∀ r, Live T r → Nonempty (Plan T m r)) :
    Row.Plan T (decoration A) (3*m+1) where
  S := State A
  loc := State.loc
  charge := State.charge
  higher x := higher x.loc x.control
  init a := ⟨.row [] a,m,0,.row .root (Nat.le_refl _) (by unfold credit; omega)⟩
  init_loc _ := rfl
  init_charge _ := rfl
  cap x := Nat.le_trans x.cap (by omega)
  length x _ _ atRow len := x.length A atRow len
  link := Link A
  step x _ _ reply := x.reply A reply
  fair _ _ links := Cost.Upper.fair guard links

/-- Lemma 22, upper estimate, in the shared round semantics. -/
theorem upper {k : Nat} (hk : 1 ≤ k) (guard : Guard T) (mismatch : Mismatches T k) :
    ∃ X, Legal T X ∧ Nonempty (Row.Plan T X (3*(k+1)+1)) := by
  let available r live := plans_exist hk guard mismatch (r := r) live
  exact ⟨decoration available,decoration_legal available,⟨privatePlan guard available⟩⟩

end Cost.Upper
