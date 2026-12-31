import Index.Recurrent

/-! Finite recurrence and stabilization in a well-founded order. -/
namespace Index.Selection
open Round

variable {α : Type}

theorem often_finite {xs : List α} {p : α → Nat → Prop}
    (ho : Often (fun i => ∃ a ∈ xs, p a i)) :
    ∃ a ∈ xs, Often (p a) := by
  induction xs with
  | nil =>
    obtain ⟨_,_,a,h,_⟩ := ho 0
    simp at h
  | cons a xs ih =>
    by_cases h : Often (p a)
    · exact ⟨a,by simp,h⟩
    obtain ⟨n,hn⟩ := not_often h
    obtain ⟨b,hb,ho'⟩ := ih (by
      intro m
      obtain ⟨i,hi,b,hb,hp⟩ := ho (max m n)
      refine ⟨i,by omega,b,?_,hp⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact False.elim (hn i (by omega) hp)
      exact hb)
    exact ⟨b,by simp [hb],ho'⟩

variable {ρ : Type} {lt : ρ → ρ → Prop}

/-- Only well-foundedness is needed. A tail argument also applies after
the last inexact redirection on a play. -/
theorem rank_tail (wf : WellFounded lt) (r : Nat → ρ) (N : Nat)
    (step : ∀ i ≥ N, r (i+1) = r i ∨ lt (r (i+1)) (r i)) :
    ∃ n ≥ N, ∀ i ≥ n, r i = r n ∧ ¬lt (r (i+1)) (r i) := by
  suffices hh : ∀ a, ∀ m ≥ N, r m = a →
       ∃ n ≥ N, ∀ i ≥ n, r i = r n ∧ ¬lt (r (i+1)) (r i) from hh _ N (Nat.le_refl _) rfl
  intro a
  induction a using wf.induction with
  | h a ih =>
    intro m hm he
    have same (j : Nat) (hj : m ≤ j) (no : ∀ i, m ≤ i → i < j → ¬lt (r (i+1)) (r i)) :
        r j = r m := by
      induction hj with
      | refl => rfl
      | @step i hi rec =>
        exact ((step i (Nat.le_trans hm hi)).resolve_right (no i hi (by omega))).trans
          (rec (fun t ht hl => no t ht (by omega)))
    by_cases drops : ∃ i, m ≤ i ∧ lt (r (i+1)) (r i)
    · obtain ⟨i,⟨hi,hl⟩,minimal⟩ := least_nat drops
      have eq := same i hi (fun j hj lt h => Nat.not_le_of_lt lt (minimal j ⟨hj,h⟩))
      rw [eq,he] at hl
      exact ih _ hl (i+1) (by omega) rfl
    · exact ⟨m,hm,fun i hi =>
        ⟨same i hi (fun j hj _ h => drops ⟨j,hj,h⟩),fun h => drops ⟨i,hi,h⟩⟩⟩

end Index.Selection
