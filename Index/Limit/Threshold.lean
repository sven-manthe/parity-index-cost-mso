import Index.Limit.Active
import Index.Limit.Pump

namespace Index.Limit

variable {op : Nat → SOp} {on mask : Nat → Bool}

/-- While active the tracked counter is exactly the original one. -/
theorem active_value (step : ∀ i, on (i+1) = track (op i) (on i) (mask i))
    (n : Nat) (live : on n = true) :
    bCount (fun i => activeOp (op i) (on i)) n = sCount op n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [step] at live
    rw [bCount,sCount]
    cases e : op i with
    | clear | checkReset =>
      cases f : on i <;> rfl
    | hold =>
      have a : on i = true := by simpa [track,e] using live
      simp only [a,activeOp,ite_true,Factor.Greedy.Op.apply]
      exact ih a
    | increment =>
      have a : on i = true := (Bool.and_eq_true_iff.mp
        (show (on i && ! mask i) = true by simpa [track,e] using live)).1
      rw [ih a,a]
      rfl

/-- Deactivate on exactly the first increment beyond the desired
strict threshold. After deactivation no increments are tracked. -/
theorem active_iff (k : Nat) (init : on 0 = true)
    (step : ∀ i, on (i+1) = track (op i) (on i) (decide (k ≤ sCount op i))) (n : Nat) :
    on n = true ↔ sCount op n ≤ k := by
  induction n with
  | zero => simp [init,sCount]
  | succ i ih =>
    rw [step,sCount]
    cases op i <;> simp [track,ih] <;> omega

theorem active_quiet (k : Nat) (init : on 0 = true)
    (step : ∀ i, on (i+1) = track (op i) (on i) (decide (k ≤ sCount op i))) :
    Quiet (fun i => activeOp (op i) (on i)) := by
  apply quiet_of_bound (b := k+1)
  intro n
  cases n with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [bCount]
    cases e : on i with
    | false => exact Nat.zero_le _
    | true =>
      rw [active_value (mask := fun j => decide (k ≤ sCount op j)) step i e]
      have h := (active_iff k init step i).mp e
      cases op i <;> simp [activeOp,Factor.Greedy.Op.apply] <;> omega

end Index.Limit
