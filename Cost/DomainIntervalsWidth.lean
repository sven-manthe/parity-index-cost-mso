import Cost.DomainUpper
import Cost.DomainWidthUpper

/-! Relation between the two return tests in Büchi presentations,
and the change of presentation in the treewidth characterization. -/
namespace Index.Domain
open Factor
variable {n l : Nat}

namespace Schema
variable {S : Schema n} {x y z : Fin n}

private theorem back (h : S.Even x y) : S.V x ∧ S.V y ∧ S.Reach y x := by
  obtain ⟨q,i,j,e,lt,rfl,rfl,last,_,_,walk⟩ := h
  have first := (walk i (Nat.le_refl _) lt).1
  have rest (k : Nat) (lo : i ≤ k) (hi : k ≤ j) : S.Reach (q k) (q j) := by
    induction gap : j-k generalizing k with
    | zero => rw [show k = j by omega]; exact .refl _
    | succ r ih =>
      exact .step (walk _ lo (by omega)).1 (ih (k+1) (by omega) (by omega) (by omega))
  exact ⟨first.1,first.2.1,by rw [← last]; exact rest _ (by omega) lt⟩

theorem NoMixed.noDouble (h : S.NoMixed) : S.NoDouble := by
  intro x l r step left right
  exact (h _ _ _ step).1 left (back right).2.1 (back right).2.2

private def VisitsTwo (S : Schema n) (x y : Fin n) :=
  ∃ (q : Nat → Fin n) (j : Nat), q 0 = x ∧ q j = y ∧
    (∃ i, i < j ∧ S.color (q i) = 2) ∧ ∀ i, i < j → S.Edge (q i) (q (i+1))

private theorem prepend (a : S.Reach x y) (b : S.VisitsTwo y z) : S.VisitsTwo x z := by
  induction a with
  | refl => exact b
  | @step i j r e _ ih =>
    obtain ⟨q,m,first,last,⟨h,lt,hit⟩,walk⟩ := ih b
    refine ⟨fun s => Nat.casesOn s i q,m+1,rfl,last,⟨h+1,by omega,hit⟩,?_⟩
    rintro (_|k) hk
    · exact show S.Edge i (q 0) by rw [first]; exact e
    · exact walk k (by omega)

/-- Start at x with the other edge, return to x, then follow the
original even return. Its visit to 2 is still strictly before the
final copy of x. -/
private theorem extend (range : ∀ q, 1 ≤ S.color q ∧ S.color q ≤ 2)
    (even : S.Even x y) (first : S.Edge x z) (rest : S.Reach z x) :
    S.Even x z := by
  have visit : S.VisitsTwo x x := by
    obtain ⟨q,i,j,e,lt,start,_,last,par,⟨h,lo,hi,hit⟩,walk⟩ := even
    have := range (q h)
    refine ⟨fun s => q (i+s),j-i,start,?_,⟨h-i,by omega,?_⟩,?_⟩
    · dsimp only
      rwa [Nat.add_sub_of_le (Nat.le_of_lt lt)]
    · dsimp only
      rw [Nat.add_sub_of_le lo]
      omega
    · intro k hk
      dsimp only
      rw [← Nat.add_assoc]
      exact (walk _ (by omega) (by omega)).1
  obtain ⟨q,m,a,b,⟨h,lt,hit⟩,walk⟩ := prepend rest visit
  let r : Nat → Fin n := fun i => Nat.casesOn i x q
  refine ⟨r,0,m+1,2,by omega,rfl,a,b,rfl,⟨h+1,Nat.zero_le _,by omega,hit⟩,?_⟩
  intro k _ hk
  refine ⟨?_,(range _).2⟩
  cases k with
  | zero => exact show S.Edge x (q 0) by rw [a]; exact first
  | succ k => exact walk k (by omega)

theorem NoDouble.noMixed (h : S.NoDouble) (range : ∀ q, 1 ≤ S.color q ∧ S.color q ≤ 2) :
    S.NoMixed := by
  intro x l r step
  constructor
  · intro left vr path
    exact h _ _ _ step left (extend range left ⟨(back left).1,vr,l,.inr step⟩ path)
  · intro right vl path
    exact h _ _ _ step (extend range right ⟨(back right).1,vl,r,.inl step⟩ path) right
end Schema

variable (P : Aut l)

theorem noDouble_of_noMixed (h : (tests P).noMixed) : (tests P).noDouble :=
  (tests P).noDouble_iff.mpr ((tests P).noMixed_iff.mp h).noDouble

theorem noMixed_of_noDouble (range : P.inside 1 1) (h : (tests P).noDouble) :
    (tests P).noMixed :=
  (tests P).noMixed_iff.mpr (((tests P).noDouble_iff.mp h).noMixed range)

theorem width_buchi_of_noMixed (h : (tests P).noMixed) :
    BoundedWidth P ∧ HasIndex P 1 1 :=
  ⟨noDouble_width P (noDouble_of_noMixed P h),noMixed_every P h P (fun _ => id)⟩

/-- Only the necessity of the two criteria is needed as input. The
width implication must apply also to the new Büchi presentation. -/
theorem mixed_width (mixed : Every P 1 1 → (tests P).noMixed)
    (double : ∀ Q : Aut l, BoundedWidth Q → (tests Q).noDouble) :
    (tests P).noMixed ↔ BoundedWidth P ∧ HasIndex P 1 1 := by
  refine ⟨width_buchi_of_noMixed P,?_⟩
  rintro ⟨⟨w,small⟩,Q,range,eq⟩
  have width : BoundedWidth Q := ⟨w,fun t a => small t ((eq t).mp a)⟩
  have h := noMixed_every Q (noMixed_of_noDouble Q range (double Q width))
  exact mixed (fun X sub => h X (fun t a => (eq t).mpr (sub t a)))

end Index.Domain
