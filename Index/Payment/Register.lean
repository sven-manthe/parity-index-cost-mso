import Index.Payment.Rounds

/-! A finite generator for the public stopping rule. Offers are
numbered 1 through N. Only the offered coordinate can overflow.
No private event is needed to update the generator. -/
namespace Index.Payment

variable {N K : Nat}

/-- Coordinate i stores the tally at offer i+1. -/
abbrev Register (N K : Nat) := (i : Fin N) → Fin ((i.val+1)*K+1)

theorem reachable_tally {N K : Nat} {Mem : Type} {S : Controller N Mem}
    {c : Config Mem} {q : Nat} (h : Reach S K c q) (j : Nat) :
    tally j c.1 ≤ j * K := by
  induction h with
  | root => simp [tally]
  | @step c q d yes mark h legal live ih =>
    by_cases hj : d = j
    · subst j
      exact live
    · change tally j ((d, yes) :: c.1) ≤ j * K
      by_cases hlt : d < j
      · simp [tally, hlt]
      · simpa [tally, hlt, hj] using ih

namespace Register

def value (w : Public) (i : Fin N) : Fin ((i.val+1)*K+1) :=
  ⟨min (tally (i.val+1) w) ((i.val+1)*K), Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

def update (r : Register N K) (i : Fin N) (yes : Bool) : Register N K :=
  fun j =>
    if i.val < j.val then ⟨0,Nat.zero_lt_succ _⟩
    else if i.val = j.val ∧ yes = true then
      ⟨min ((r j).val + 1) ((j.val+1)*K), Nat.lt_succ_of_le (Nat.min_le_right ..)⟩
    else r j

def step (r : Register N K) (i : Fin N) (yes : Bool) : Option (Register N K) :=
  if (r i).val + bit yes ≤ (i.val+1)*K then some (update r i yes) else none

theorem update_value (w : Public) (i : Fin N) (yes : Bool) :
    update (K := K) (value w) i yes = value ((i.val+1,yes)::w) := by
  funext j
  apply Fin.ext
  by_cases lt : i.val < j.val
  · simp [value,update,tally,lt]
  by_cases eq : i.val = j.val
  · cases yes <;> simp [value,update,tally,eq] <;> omega
  simp [value,update,tally,lt,eq]

theorem initial (i : Fin N) : (value (K := K) [] i).val = 0 := by
  simp [value,tally]

/-- At every reachable history, including one where the next payment
would overflow, the finite generator computes exactly the sink test. -/
theorem step_correct {Mem : Type} {S : Controller N Mem} {c : Config Mem} {q : Nat}
    (h : Reach S K c q) (i : Fin N) (yes : Bool) :
    step (K := K) (value c.1) i yes =
      if tally (i.val+1) ((i.val+1,yes)::c.1) ≤ (i.val+1)*K
      then some (value ((i.val+1,yes)::c.1)) else none := by
  have cap := reachable_tally h (i.val+1)
  unfold step
  rw [update_value]
  have v : (value (K := K) c.1 i).val = tally (i.val+1) c.1 := Nat.min_eq_left cap
  rw [v]
  simp [tally,bit]
  rfl

end Register
end Index.Payment
