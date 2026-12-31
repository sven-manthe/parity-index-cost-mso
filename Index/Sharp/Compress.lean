import Index.Sharp.Spec

/-! Eliminating steps which leave the deeper layers idle. Priorities
of the retained steps use an even offset of two. -/
namespace Index.Sharp
open Round

theorem small_tail (p : Nat → Nat) (n : Nat) (sm : ∀ i, p (n+i) ≤ 1) :
    MaxEven p ↔ ¬ Round.Often (fun i => p (n+i) = 1) := by
  constructor
  · rintro ⟨e,even,recurs,m,upper⟩ ones
    obtain ⟨i,ni,hit⟩ := recurs n
    have le := sm (i-n)
    rw [Nat.add_sub_of_le ni] at le
    obtain ⟨j,mj,one⟩ := ones m
    have := upper (n+j) (by omega)
    omega
  · intro no
    obtain ⟨m, miss⟩ := not_often no
    have zero (i : Nat) (hi : n+m ≤ i) : p i = 0 := by
      have ne : p (n + (i-n)) ≠ 1 := miss (i-n) (by omega)
      have le := sm (i-n)
      rw [Nat.add_sub_of_le (show n ≤ i by omega)] at le ne
      omega
    exact ⟨0,rfl,fun j => ⟨n+m+j, by omega, zero _ (by omega)⟩,
      n+m,fun i hi => Nat.le_of_eq (zero i hi)⟩

private theorem parity_times (p q t : Nat → Nat)
    (ge : ∀ n, n ≤ t n)
    (priority : ∀ i, p (t i) = q i + 2)
    (covers : ∀ n i, t n ≤ i → 2 ≤ p i → ∃ k ≥ n, t k = i) :
    MaxEven q ↔ MaxEven p := by
  constructor
  · rintro ⟨e,even,recurs,m,upper⟩
    refine ⟨e+2, by omega, ?_, t m, ?_⟩
    · intro n
      obtain ⟨i,hi,hit⟩ := recurs n
      exact ⟨t i, Nat.le_trans hi (ge i), by rw [priority,hit]⟩
    · intro i hi
      by_cases big : 2 ≤ p i
      · obtain ⟨k,hk,rfl⟩ := covers m i hi big
        rw [priority]
        exact Nat.add_le_add_right (upper k hk) 2
      · omega
  · rintro ⟨e,even,recurs,m,upper⟩
    have big : 2 ≤ e := by
      have h := upper (t m) (ge m)
      rw [priority] at h
      omega
    refine ⟨e-2, by omega, ?_, m, ?_⟩
    · intro n
      obtain ⟨i,hi,hit⟩ := recurs (t n)
      obtain ⟨k,hk,rfl⟩ := covers n i hi (by omega)
      rw [priority] at hit
      exact ⟨k,hk,by omega⟩
    · intro i hi
      have h := upper (t i) (Nat.le_trans hi (ge i))
      rw [priority] at h
      omega

theorem compress {L : Type} (R : L → L → Nat → Prop) (a : Nat → L) (p : Nat → Nat)
    (steps : ∀ i, (a (i+1) = a i ∧ p i ≤ 1) ∨ ∃ q, R (a i) (a (i+1)) q ∧ p i = q+2)
    (often : Round.Often (fun i => 2 ≤ p i)) :
    ∃ (b : Nat → L) (q : Nat → Nat),
      b 0 = a 0 ∧ (∀ i, R (b i) (b (i+1)) (q i)) ∧ (MaxEven q ↔ MaxEven p) := by
  obtain ⟨next, hits⟩ := Classical.axiomOfChoice
    (fun n => least_nat (p := fun j => n ≤ j ∧ 2 ≤ p j) (often n))
  have idle (n : Nat) : a (next n) = a n := by
    suffices ∀ i, n ≤ i → i ≤ next n → a i = a n from
      this _ (hits n).1.1 (Nat.le_refl _)
    intro i
    induction i with
    | zero =>
      intro ni _
      rw [show n = 0 by omega]
    | succ i ih =>
      intro ni hi
      rcases Nat.eq_or_lt_of_le ni with eq|lt
      · rw [eq]
      rcases steps i with h|⟨q,_,h⟩
      · exact h.1.trans (ih (by omega) (by omega))
      · have := (hits n).2 i ⟨by omega,by omega⟩
        omega
  let t : Nat → Nat := Nat.rec (next 0) (fun _ i => next (i+1))
  have succ (n : Nat) : t (n+1) = next (t n+1) := rfl
  have ge (i : Nat) : i ≤ t i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [succ]
      exact Nat.le_trans (Nat.succ_le_succ ih) (hits _).1.1
  have big (i : Nat) : 2 ≤ p (t i) := by
    cases i with
    | zero => exact (hits 0).1.2
    | succ i => exact (hits (t i+1)).1.2
  have carries (i : Nat) :
      ∃ q, R (a (t i)) (a (t (i+1))) q ∧ p (t i) = q + 2 := by
    rw [succ, idle]
    rcases steps (t i) with h|h
    · have := big i
      omega
    · exact h
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice carries
  refine ⟨fun i => a (t i), q, idle 0, fun i => (hq i).1, ?_⟩
  apply parity_times p q t ge (fun i => (hq i).2)
  intro n i hi hit
  obtain ⟨k,⟨nk,ik⟩,minimal⟩ := least_nat (p := fun k => n ≤ k ∧ i ≤ t k)
    ⟨i, Nat.le_trans (ge n) hi, ge i⟩
  refine ⟨k,nk,Nat.le_antisymm ?_ ik⟩
  rcases Nat.eq_or_lt_of_le nk with rfl|lt
  · exact hi
  cases k with
  | zero => omega
  | succ k =>
    rw [succ]
    apply (hits _).2 i
    refine ⟨?_,hit⟩
    exact Nat.lt_of_not_ge (fun bad => Nat.not_succ_le_self k (minimal k ⟨by omega,bad⟩))

end Index.Sharp
