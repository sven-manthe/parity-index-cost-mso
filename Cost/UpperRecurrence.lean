import Index.Recurrent

namespace Cost.Upper
open Index.Round

/-- A recurrent event detected in a bounded set of columns has a recurrent column. -/
theorem often_bounded_exists {P : Nat → Nat → Prop} {k : Nat}
    (h : Often (fun j => ∃ p < k, P j p)) :
    ∃ p < k, Often (fun j => P j p) := by
  induction k with
  | zero =>
    obtain ⟨j,_,p,hp,_⟩ := h 0
    omega
  | succ k ih =>
    by_cases hk : Often (fun j => P j k)
    · exact ⟨k,by omega,hk⟩
    obtain ⟨n,hn⟩ := not_often hk
    obtain ⟨p,hp,ho⟩ := ih (by
      intro q
      obtain ⟨j,hj,p,hp,hP⟩ := h (max q n)
      exact ⟨j,by omega,p,by
        have hne : p ≠ k := fun he => hn j (by omega) (he ▸ hP)
        omega,hP⟩)
    exact ⟨p,by omega,ho⟩

/-- If small values occur arbitrarily late, some least recurring value
is itself small and is an eventual lower bound for all values. -/
theorem least_recurring {f : Nat → Nat} {m : Nat}
    (h : Often (fun j => f j ≤ m)) :
    ∃ d ≤ m, Often (fun j => f j = d) ∧ Eventually (fun j => d ≤ f j) := by
  have someValue : ∃ d ≤ m, Often (fun j => f j = d) := by
    obtain ⟨d,hd,rec⟩ := often_bounded_exists (P := fun j d => f j = d)
      (k := m+1) (fun n => by
        obtain ⟨j,hj,hf⟩ := h n
        exact ⟨j,hj,f j,by omega,rfl⟩)
    exact ⟨d,by omega,rec⟩
  obtain ⟨d,rec,least⟩ := least_nat (p := fun d => Often (fun j => f j = d))
    (by obtain ⟨e,_,h⟩ := someValue; exact ⟨e,h⟩)
  refine ⟨d,?_,rec,?_⟩
  · obtain ⟨e,he,h⟩ := someValue
    exact Nat.le_trans (least e h) he
  · apply Classical.byContradiction; intro hn
    have low : Often (fun j => ∃ e < d, f j = e) := by
      intro n
      apply Classical.byContradiction; intro hnone
      apply hn
      exact ⟨n,fun j hj => by
        apply Classical.byContradiction; intro hl
        exact hnone ⟨j,hj,f j,by omega,rfl⟩⟩
    obtain ⟨e,he,h⟩ := often_bounded_exists low
    have := least e h
    omega

end Cost.Upper
