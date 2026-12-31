import Cost.DomainForcePath
import Cost.DomainForceStack

/-! No finite-state answer to the Appendix B challenge. Level c forces
an edge score at least c before returning to the supplied continuation,
independently of the history leading to this call. -/
namespace Index.Domain.Challenge
open Factor

namespace Stack
variable {lo w m : Nat} (A : Answer lo w m (paint lo w m))

/-- The remaining stack after i complete repetitions of level c. Only
odd levels have a fixed number of repetitions. -/
private def pending (m c : Nat) (s : List Nat) (i : Nat) :=
  if c % 2 = 0 then c :: s else List.replicate (m+1-i) c ++ s

private theorem next_call {i c : Nat} (s : List Nat)
    (live : (c+1) % 2 = 0 ∨ i < m+1) :
    (pending m (c+1) s i).headD 0 = c+1 ∧
    step lo m (pending m (c+1) s i) false = push lo m c (pending m (c+1) s (i+1)) := by
  by_cases even : (c+1) % 2 = 0
  · simp [pending,step,even]
  have lt := live.resolve_left even
  simp only [pending,ite_eq_right even,show m+1-i = m+1-(i+1)+1 by omega,
    List.replicate_succ,List.cons_append,List.headD_cons,step,true_and]

theorem force_call (c : Nat) (above : lo < c) (u : Addr) (s : List Nat)
    (start : stack lo w m u = push lo m c s) :
    ∃ v, stack lo w m v = s ∧ Segment A c c u v := by
  induction c generalizing u s with
  | zero => omega
  | succ c ih =>
    let X (i : Nat) := {a : Addr // stack lo w m a = pending m (c+1) s i}
    let live (i : Nat) := (c+1) % 2 = 0 ∨ i < m+1
    let first : X 0 := ⟨u,by simpa [pending,push,above] using start⟩
    have round (i : Nat) (a : X i) : ∃ b : X (i+1), live i →
        Segment A (c+1) c a.val b.val := by
      by_cases run : live i
      · obtain ⟨color,move⟩ := next_call (lo := lo) s run
        have level : paint lo w m a.val = c+1 := by rw [paint,a.property,color]
        have down : stack lo w m (a.val++[false]) = push lo m c (pending m (c+1) s (i+1)) := by
          rw [child,a.property,move]
        have head := Segment.single A (Nat.le_of_eq level) false
        by_cases more : lo < c
        · obtain ⟨v,hv,part⟩ := ih more _ _ down
          exact ⟨⟨v,hv⟩,fun _ => head.join part (Nat.le_refl _) (Nat.le_succ _)
            (.inr (Nat.le_refl _))⟩
        · rw [push,ite_eq_right more] at down
          have low : c = lo := by omega
          exact ⟨⟨_,down⟩,fun _ => by simp only [low] at head ⊢; exact head⟩
      · have odd : (c+1) % 2 ≠ 0 := fun h => run (.inl h)
        have done : m+1 ≤ i := Nat.le_of_not_gt fun h => run (.inr h)
        refine ⟨⟨a.val,?_⟩,fun h => (run h).elim⟩
        rw [a.property]
        simp [pending,odd,Nat.sub_eq_zero_of_le done,Nat.sub_eq_zero_of_le (Nat.le.step done)]
    let seq : ∀ i, X i := Nat.rec first (fun i a => (round i a).choose)
    let f (i : Nat) := (seq i).val
    have level (i) (h : live i) : paint lo w m (f i) = c+1 := by
      rw [paint,show stack lo w m (f i) = _ from (seq i).property]
      exact (next_call (lo := lo) s h).1
    have part (i) : live i → Segment A (c+1) c (f i) (f (i+1)) :=
      (round i (seq i)).choose_spec
    by_cases even : (c+1) % 2 = 0
    · obtain ⟨i,high⟩ := Segment.even even f (fun k => part k (.inl even))
      refine ⟨f i ++ [true],?_,high.join (Segment.single A
        (Nat.le_of_eq (level i (.inl even))) true) (Nat.le_refl _) (Nat.le_refl _)
        (.inl (Nat.le_refl _))⟩
      rw [child,show stack lo w m (f i) = _ from (seq i).property]
      simp [pending,even,step]
    · refine ⟨f (m+1),?_,Segment.odd (show (c+1) % 2 = 1 by omega) f
        (fun i h => level i (.inr h)) (fun i h => part i (.inr h))⟩
      rw [show stack lo w m (f (m+1)) = _ from (seq (m+1)).property]
      simp [pending,even]

end Stack

theorem no_answer (lo w m : Nat) :
    ¬ Nonempty (Answer lo w m (Stack.paint lo w m)) := by
  rintro ⟨A⟩
  obtain ⟨v,_,high⟩ := Stack.force_call A (lo+w+1) (by omega) [] [] rfl
  obtain ⟨δ,onV,_⟩ := Cost.Prefix.covers_address v false
  obtain ⟨i,_,_,hit⟩ := high.hit δ onV
  exact Nat.not_lt_of_ge (A.range _ _).2 hit

theorem force (lo w m : Nat) (mixed : Bool)
    (bound : mixed = true → lo = 0 ∧ w = 2) :
    ∃ p, Good (lo+w+1) mixed p ∧ ¬ Nonempty (Answer lo w m p) := by
  refine ⟨_,Stack.good lo w m mixed bound,no_answer lo w m⟩

end Index.Domain.Challenge
