import Cost.DomainWordEncoding

/-! Legal run fragments along finite stems. A fragment records its
maximum from the entry up to but excluding its exit. -/
namespace Index.Domain.Encoding.WordCode
open Factor
variable {l : Nat}
namespace Fragment
variable (P : Aut l)

def sideTest (q : P.Q) (F : Fixed l) :=
  subsetTest guidableComplement Limit.trees.adapt F.gen.aut (fromState P q)

theorem sideTest_iff (q : P.Q) (F : Fixed l) :
    sideTest P q F ↔ (fromState P q).accepts F.tree := by
  rw [sideTest,subset_iff]
  simp [Cost.Prefix.Deactivate.Generator.singleton,Fixed.tree]

def stepTest (q : P.Q) (x : Layer l) (y : P.Q) :=
  (List.finRange P.states).any fun z =>
    P.delta x.label q (if x.dir then z else y) (if x.dir then y else z) &&
    sideTest P z x.side

theorem stepTest_iff (q : P.Q) (x : Layer l) (y : P.Q) :
    stepTest P q x y ↔ Count.Step P q (layer x) y := by
  simp [stepTest,sideTest_iff,Count.Step,layer,List.mem_finRange]
  rfl

def Valid (s : Stem l) (q r : P.Q) (m : Nat) (p : Nat → P.Q) :=
  p 0 = q ∧ p s.length = r ∧
  (∀ i (hi : i < s.length),
    Count.Step P (p i) (layer (s.get ⟨i,hi⟩)) (p (i+1)) ∧ P.priority (p i) ≤ m) ∧
  ∃ i, i < s.length ∧ P.priority (p i) = m

def check (s : Stem l) (q r : P.Q) (m : Nat) (p : Nat → P.Q) :=
  decide (p 0 = q ∧ p s.length = r) &&
  ((List.finRange s.length).all fun i =>
    stepTest P (p i.val) (s.get i) (p (i.val+1)) && decide (P.priority (p i.val) ≤ m)) &&
  (List.finRange s.length).any fun i => decide (P.priority (p i.val) = m)

theorem check_iff (s : Stem l) (q r : P.Q) (m : Nat) (p : Nat → P.Q) :
    check P s q r m p ↔ Valid P s q r m p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,
    forall_const,stepTest_iff,List.any_eq_true,true_and,and_assoc,Valid]
  constructor
  · rintro ⟨first,last,moves,i,h⟩
    exact ⟨first,last,fun j hj => moves ⟨j,hj⟩,i,i.isLt,h⟩
  · rintro ⟨first,last,moves,i,hi,h⟩
    exact ⟨first,last,fun j => moves j.val j.isLt,⟨i,hi⟩,h⟩

private def extend {n : Nat} (p : Fin (n+1) → P.Q) (i : Nat) :=
  p ⟨min i n,by omega⟩

def test (s : Stem l) (q r : P.Q) (m : Nat) :=
  (Listing.arr (s.length+1) (.fin P.states)).elems.any fun p =>
    check P s q r m (extend P p)

theorem test_iff (s : Stem l) (q r : P.Q) (m : Nat) :
    test P s q r m ↔ ∃ p, Valid P s q r m p := by
  rw [test,List.any_eq_true]
  constructor
  · rintro ⟨p,_,h⟩
    exact ⟨_,(check_iff ..).mp h⟩
  · rintro ⟨p,first,last,moves,i,hi,h⟩
    let a : Fin (s.length+1) → P.Q := fun j => p j
    have e (j) (le : j ≤ s.length) : extend P a j = p j := by simp [extend,a,Nat.min_eq_left le]
    refine ⟨a,Listing.covers _ _,(check_iff ..).mpr ⟨?_,?_,?_,i,hi,?_⟩⟩
    · rw [e _ (by omega),first]
    · rw [e _ (by omega),last]
    · intro j hj
      rw [e _ (by omega),e _ (by omega)]
      exact moves j hj
    · rw [e _ (by omega),h]

theorem greatest (p : Nat → P.Q) (n : Nat) (pos : 0 < n) :
    ∃ z, (∀ i, i < n → P.priority (p i) ≤ P.priority z) ∧
      ∃ i, i < n ∧ P.priority (p i) = P.priority z := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨p 0,fun i hi => ?_,0,by omega,rfl⟩
      rw [show i = 0 by omega]; omega
    obtain ⟨z,bound,i,hi,hit⟩ := ih (by omega)
    by_cases le : P.priority (p n) ≤ P.priority z
    · refine ⟨z,fun j hj => ?_,i,by omega,hit⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
      · exact le
      exact bound _ lt
    · refine ⟨p n,fun j hj => ?_,n,by omega,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
      · exact Nat.le_refl _
      exact Nat.le_trans (bound _ lt) (by omega)

end Fragment
end Index.Domain.Encoding.WordCode
