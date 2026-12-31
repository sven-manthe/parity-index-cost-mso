import Index.Limit.Quiet
import Index.Sharp.UFacts

/-! A finite path exceeding the number of states has a repeatable
increment without any intervening reset. Repetition violates Quiet. -/
namespace Index.Limit
open Round Factor

private theorem first_increment {op : Nat → BOp} {k N : Nat}
    (big : k < bCount op N) :
    ∃ i < N, bCount op i = k ∧ op i = .incrementCheck ∧
      ∀ j, i ≤ j → j < N → op j ≠ .clear := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero _ big)
  | succ N ih =>
    rw [bCount] at big
    have no : op N ≠ .clear := by
      intro h
      rw [h] at big
      exact Nat.not_lt_zero _ big
    by_cases earlier : k < bCount op N
    · obtain ⟨i,hi,eq,inc,noclear⟩ := ih earlier
      refine ⟨i,by omega,eq,inc,?_⟩
      intro j ij hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
      · exact no
      exact noclear j ij lt
    have hit : op N = .incrementCheck := by
      cases h : op N with
      | clear => exact False.elim (no h)
      | hold =>
        rw [h] at big
        exact False.elim (earlier big)
      | incrementCheck => rfl
    rw [hit,Greedy.Op.apply] at big
    exact ⟨N,by omega,by omega,hit,fun j nj hj => by rw [show j = N by omega]; exact no⟩

private theorem repeat_indices {a b : Nat} (ab : a < b) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < b) ∧
      (∀ i, t (i+1) = if t i+1 = b then a else t i+1) ∧
      (∀ i ≥ a, a ≤ t i) ∧ Often (fun i => t i = a) := by
  let t : Nat → Nat := Nat.rec 0 (fun _ z => if z+1 = b then a else z+1)
  have succ (i : Nat) : t (i+1) = if t i+1 = b then a else t i+1 := rfl
  have bound (i : Nat) : t i < b := by
    induction i with
    | zero => change 0 < b; omega
    | succ i ih => rw [succ]; split <;> omega
  have lo (i : Nat) : min i a ≤ t i := by
    induction i with
    | zero => omega
    | succ i ih => rw [succ]; split <;> omega
  refine ⟨t,rfl,bound,succ,fun i hi => by have := lo i; omega,?_⟩
  apply Classical.byContradiction
  intro finite
  obtain ⟨n,never⟩ := not_often finite
  have growth (k : Nat) : k ≤ t (n+k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have miss : t (n+k+1) ≠ a := never (n+k+1) (by omega)
      rw [show n+(k+1) = n+k+1 by omega, succ]
      rw [succ] at miss
      split at miss
      next => exact False.elim (miss rfl)
      next h => rw [ite_eq_right h]; omega
  exact Nat.not_le_of_lt (bound _) (growth b)

theorem pump_bound {Q I : Type} (states : Listing Q) (valid : Q → I → Q → Prop)
    (op : Q → I → BOp) (q : Nat → Q) (x : Nat → I) (N : Nat)
    (path : ∀ i, i < N → valid (q i) (x i) (q (i+1)))
    (quiet : ∀ (v : Nat → Q) (u : Nat → I), v 0 = q 0 →
      (∀ i, valid (v i) (u i) (v (i+1))) → Quiet (fun i => op (v i) (u i))) :
    bCount (fun i => op (q i) (x i)) N ≤ states.elems.length := by
  apply Nat.le_of_not_gt
  intro high
  let ops := fun i => op (q i) (x i)
  have marks (k : Fin (states.elems.length+1)) :=
    first_increment (op := ops) (k := k.val) (N := N)
      (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ k.isLt) high)
  obtain ⟨mark, marked⟩ := Classical.axiomOfChoice marks
  obtain ⟨code, decodes⟩ := Classical.axiomOfChoice
    (fun k => states.onto (q (mark k)))
  obtain ⟨i,j,ij,same⟩ := Sharp.finite_collision code
  have loop : q (mark i) = q (mark j) := by
    rw [← decodes i, same, decodes j]
  obtain ⟨iN,ci,inc,no⟩ := marked i
  obtain ⟨jN,cj,_,no'⟩ := marked j
  have lt : mark i < mark j := by
    apply Nat.lt_of_not_ge
    intro ji
    have h := no_clear_mono (op := ops) ji (fun t jt ti => no' t jt (by omega))
    omega
  obtain ⟨t,t0,below,step,above,often⟩ := repeat_indices lt
  have follows (n : Nat) : valid (q (t n)) (x (t n)) (q (t (n+1))) := by
    have h := path (t n) (Nat.lt_trans (below n) jN)
    rw [step]
    split
    next eq => rw [eq] at h; rw [loop]; exact h
    next => exact h
  have h : Quiet (fun n => ops (t n)) :=
    quiet (fun n => q (t n)) (fun n => x (t n)) (congrArg q t0) follows
  rcases h with clears | finite
  · obtain ⟨n,hn,clr⟩ := clears (mark i)
    exact no (t n) (above n hn) (Nat.lt_trans (below n) jN) clr
  · apply finite
    intro n
    obtain ⟨m,hm,hit⟩ := often n
    change t m = mark i at hit
    exact ⟨m,hm,(congrArg ops hit).trans inc⟩

end Index.Limit
