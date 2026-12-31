import Cost.Guess
import Cost.PrefixSome

/-! Composition for the positive order. The inner predicate may
already have undergone any uniform two-sided change of thresholds.
There is one cap for all Y and one assignment of Z per Y. -/
namespace Cost.Prefix
open Index Index.Factor
variable {l m n : Nat} {Y Z : Type}
  (ys : Listing Y) (zs : Listing Z) (left : Fin l → Y → Fin m)
  (right : Fin m → Z → Fin n) (B : BTree n)

def outer := supremum (B.infimum zs right).convert ys left

def decideOuter := someFinite (outer ys zs left right B)

def sentence (C : InputTree n → Nat → Prop) :=
  ∃ (b : Nat) (t : InputTree l), ∀ y : Addr → Y, ∃ z : Addr → Z,
    C (join right (join left t y) z) b

theorem outer_iff :
    decideOuter ys zs left right B = true ↔ sentence left right B.low := by
  rw [decideOuter,someFinite_iff]
  obtain ⟨_,_,u,d⟩ := (B.infimum zs right).polynomial
  constructor
  · rintro ⟨t,k,h⟩
    refine ⟨(B.infimum zs right).down k,t,fun y => (B.infimum_iff zs right _ _).mp
      (d k _ (fun high => h ((supremum_iff ..).mpr ⟨y,high⟩)))⟩
  · rintro ⟨b,t,all⟩
    refine ⟨t,(B.infimum zs right).up b,fun high => ?_⟩
    obtain ⟨y,big⟩ := (supremum_iff ..).mp high
    exact u b _ ((B.infimum_iff zs right _ _).mpr (all y)) big

def Uniform (C D : InputTree n → Nat → Prop) :=
  ∀ b, ∃ k, ∀ t, C t b → D t k

theorem preserve {C D : InputTree n → Nat → Prop} (comp : Uniform C D)
    (sat : sentence left right C) : sentence left right D := by
  obtain ⟨b,t,h⟩ := sat
  obtain ⟨k,c⟩ := comp b
  refine ⟨k,t,fun y => ?_⟩
  obtain ⟨z,hz⟩ := h y
  exact ⟨z,c _ hz⟩

theorem boundary {C : InputTree n → Nat → Prop} (up : Uniform C B.low) (down : Uniform B.low C) :
    decideOuter ys zs left right B = true ↔ sentence left right C :=
  (outer_iff ys zs left right B).trans ⟨preserve left right down,preserve left right up⟩

end Cost.Prefix
