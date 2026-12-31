import Std
/-! Unbounded sequential search with proof-erased termination. -/
namespace Index.Least

/-- Only the proof of termination refers to the existential witness.
The computational arguments are the predicate and the current index. -/
private def scan (p : Nat → Bool) (success : ∃ k, p k = true) (i : Nat)
    (bound : i ≤ Classical.choose success) :
    {k // p k = true ∧ i ≤ k ∧ ∀ j, i ≤ j → j < k → p j = false} :=
  if h : p i then ⟨i,h,by omega,by intros; omega⟩
  else
    have fail : p i = false := by simp [h]
    have lt : i < Classical.choose success := by
      have ne : i ≠ Classical.choose success := by
        intro e
        exact h (e.symm ▸ Classical.choose_spec success)
      omega
    let r := scan p success (i+1) lt
    ⟨r.val,r.property.1,Nat.le_trans (Nat.le_succ _) r.property.2.1,by
      intro j lo hi
      by_cases eq : j = i
      · exact eq.symm ▸ fail
      exact r.property.2.2 _ (by omega) hi⟩
termination_by Classical.choose success - i
decreasing_by omega

def find (p : Nat → Bool) (success : ∃ k, p k = true) :
    {k // p k = true ∧ ∀ j < k, p j = false} :=
  let r := scan p success 0 (Nat.zero_le _)
  ⟨r.val,r.property.1,fun j => r.property.2.2 j (Nat.zero_le _)⟩

end Index.Least
