import Index.CostMachines
import Index.Recurrent

/-! A necessary recurrence condition for a bounded counter stream. -/
namespace Index.Limit
open Round Factor

def Quiet (op : Nat → BOp) : Prop :=
  Often (fun i => op i = .clear) ∨ ¬Often (fun i => op i = .incrementCheck)

theorem no_clear_mono {op : Nat → BOp} {i j : Nat} (ij : i ≤ j)
    (noclear : ∀ t, i ≤ t → t < j → op t ≠ .clear) :
    bCount op i ≤ bCount op j := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with eq | lt
    · exact Nat.le_of_eq (congrArg (bCount op) eq)
    have h := ih (by omega) (fun t it tj => noclear t it (by omega))
    have no := noclear j (by omega) (Nat.lt_succ_self _)
    rw [bCount]
    cases hOp : op j with
    | clear => exact False.elim (no hOp)
    | hold => exact h
    | incrementCheck => exact Nat.le_succ_of_le h

theorem quiet_of_bound {op : Nat → BOp} {b : Nat} (cap : ∀ n, bCount op n ≤ b) :
    Quiet op := by
  apply Classical.or_iff_not_imp_left.mpr
  intro finite infinite
  obtain ⟨n, no⟩ := not_often finite
  have high (m : Nat) : ∃ i ≥ n, m ≤ bCount op i := by
    induction m with
    | zero => exact ⟨n,Nat.le_refl _,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨i,hi,mi⟩ := ih
      obtain ⟨j,hj,inc⟩ := infinite i
      have le := no_clear_mono (op := op) hj (fun t it _ => no t (by omega))
      refine ⟨j+1,by omega,?_⟩
      change op j = .incrementCheck at inc
      rw [bCount,inc]
      exact Nat.succ_le_succ (Nat.le_trans mi le)
  obtain ⟨i,_,big⟩ := high (b+1)
  exact Nat.not_succ_le_self b (Nat.le_trans big (cap i))

end Index.Limit
