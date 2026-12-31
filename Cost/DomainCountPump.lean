import Cost.DomainCountClock
import Index.Sharp.UFacts

/-! A direct pumping proof of the word lower bound. On a sufficiently
late block of zeros the run has stopped visiting bad edges. Repeat
a segment between equal states. -/
namespace Index.Domain.Count
open Factor Round

private theorem repeat_interval {a b : Nat} (lt : a < b) :
    ∃ t : Nat → Nat, t 0 = 0 ∧ (∀ i, t i < b) ∧ (∀ i, i < a → t i = i) ∧
      (∀ i, a ≤ i → a ≤ t i) ∧
      ∀ i, t (i+1) = t i+1 ∨ (t i+1 = b ∧ t (i+1) = a) := by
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
  refine ⟨t,rfl,bound,?_,fun i hi => by have := lo i; omega,?_⟩
  · intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro h
      rw [succ,ih (by omega)]; split <;> omega
  · intro i
    rw [succ]; split <;> omega

namespace WordCode
def Inf (w : Word.Ray) := Often (fun i => w i = true)

private theorem test_word (n : Nat) :
    ∃ w, Inf w ∧ ∀ N, ∃ k ≥ N, ∀ i, k ≤ i → i < k+n → w i = false := by
  let T : Clock := ⟨0,n+1,by omega⟩
  let w (i) := decide ((T.slot i).val = n)
  refine ⟨w,?_,?_⟩
  · intro N
    have := T.start_large N
    exact ⟨T.start N+n,by omega,decide_eq_true (by simpa only [Nat.zero_add] using
      (show (T.slot (T.start N+n)).val = 0+n from (T.slice N n (Nat.lt_succ_self _)).2))⟩
  · intro N
    refine ⟨T.start N,T.start_large _,?_⟩
    intro i hi lt
    have h := (T.slice N (i-T.start N) (show i-T.start N < n+1 by omega)).2
    rw [Nat.add_sub_of_le hi] at h
    change (T.slot i).val = 0+(i-T.start N) at h
    exact decide_eq_false (by omega)

/-- Infinitely many ones is not a nondeterministic co-Büchi word
language, even allowing the bad predicate to depend on a whole edge. -/
theorem word_lower_bound {n : Nat} (initial : Fin n → Prop)
    (step bad : Fin n → Bool → Fin n → Prop) :
    ¬ ∀ w : Word.Ray, Inf w ↔ ∃ p : Nat → Fin n, initial (p 0) ∧
      (∀ i, step (p i) (w i) (p (i+1))) ∧
      Eventually (fun i => ¬bad (p i) (w i) (p (i+1))) := by
  intro spec
  obtain ⟨w,inf,zeros⟩ := test_word n
  obtain ⟨p,start,leg,N,safe⟩ := (spec w).mp inf
  obtain ⟨k,hk,hz⟩ := zeros N
  obtain ⟨i,j,lt,eq⟩ := Sharp.finite_collision (fun r : Fin (n+1) => p (k+r.val))
  obtain ⟨t,init,bounded,before,after,next⟩ :=
    repeat_interval (Nat.add_lt_add_left lt k)
  have succ (r) : p (t (r+1)) = p (t r+1) := by
    rcases next r with f|⟨f,g⟩
    · rw [f]
    · rw [g,f]; exact eq
  have no : ¬ Inf (w ∘ t) := by
    intro many
    obtain ⟨r,hr,h⟩ := many (k+i.val)
    have z := hz (t r) (by have := after r hr; omega) (by have := bounded r; omega)
    exact Bool.false_ne_true (z.symm.trans h)
  apply no
  refine (spec _).mpr ⟨p ∘ t,by simpa only [Function.comp_apply,init] using start,
    fun r => ?_,k+i.val,fun r hr => ?_⟩
  · simp only [Function.comp_apply,succ]
    exact leg _
  · simp only [Function.comp_apply,succ]
    exact safe _ (by have := after r hr; omega)

end WordCode
end Index.Domain.Count
