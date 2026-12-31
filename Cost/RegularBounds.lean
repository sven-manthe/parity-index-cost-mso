import Cost.Limited
import Cost.Cap
import Cost.ProjectionDecision

/-! Regular inputs suffice separately at each pair of bounds.
Neither monotonicity nor a computable choice of bounds is required. -/
namespace Cost.Prefix
open Index
variable {l : Nat}

def RegularLevels (F : InputTree l → Nat → Prop) :=
  ∀ k, ∃ A : Aut l, ∀ t, A.accepts t ↔ F t k

theorem regular_B (B : BTree l) : RegularLevels B.low :=
  fun k => ⟨B.capAut k,B.capAut_iff k⟩

theorem regular_S (S : STree l) : RegularLevels (fun t k => ¬ S.high t k) :=
  fun k => ⟨sublevel S k,sublevel_iff S k⟩

theorem regular_project {w : Nat} (F : Projection.Source l w) : RegularLevels F.project :=
  fun k => ⟨F.capAut k,F.capAut_iff k⟩

variable {F G : InputTree l → Nat → Prop}

theorem regular_bounds (f : RegularLevels F) (g : RegularLevels G) (b c : Nat) :
    (∀ t, (∃ n, Generated t n) → G t b → F t c) ↔ (∀ t, G t b → F t c) := by
  obtain ⟨A,a⟩ := g b
  obtain ⟨B,d⟩ := f c
  constructor
  · intro h t ht
    exact (d t).mp (inclusion_of_generated A B (fun s n gen hs =>
      (d s).mpr (h s ⟨n,gen⟩ ((a s).mp hs))) t ((a t).mpr ht))
  · exact fun h t _ => h t

theorem regular_domination (f : RegularLevels F) (g : RegularLevels G) :
    (∀ b, ∃ c, ∀ t, (∃ n, Generated t n) → G t b → F t c) ↔ Uniform G F :=
  forall_congr' fun b => exists_congr (regular_bounds f g b)

end Cost.Prefix
