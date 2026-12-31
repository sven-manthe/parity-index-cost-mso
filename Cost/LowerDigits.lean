import Cost.Digits

namespace Cost.Digits

/-- The selected No leaves the tested prefix and the mode digit unchanged. -/
theorem main_no {n h k : Nat} {x y : Charges} {p : Word}
    (dom : Dominates n x p) (round : Round x y h .main) (later : h+1 ≤ k) :
    Dominates n y (clear p k) ∧ clear p k (h+1) = p (h+1) := by
  refine ⟨main dom round (fun j hj => ?_), by simp [clear,later]⟩
  simp [clear,show j ≤ k by omega]

/-- A selected Yes is checked at its effective index. It preserves
all the tested digits and increases the mode digit exactly on equality
of the effective index and the mode. -/
theorem main_yes {n h k : Nat} {x y : Charges} {p : Word}
    (dom : Dominates n x p) (round : Round x y h .main) (later : h+1 ≤ k) :
    Dominates n y (inc p k) ∧ p (h+1) ≤ inc p k (h+1) ∧
      (inc p k (h+1) = p (h+1) → h+1 < k) := by
  refine ⟨main dom round (fun j hj => ?_), ?_, ?_⟩
  · simp [inc,show j < k by omega]
  · by_cases eq : h+1 = k
    · simp [inc,eq]
    · simp [inc,show h+1 < k by omega]
  · intro same
    apply Nat.lt_of_not_ge
    intro hle
    have eq : h+1 = k := by omega
    simp [inc,eq] at same

end Cost.Digits
