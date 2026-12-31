import Cost.AlternatingInitial
import Cost.AlternatingSeparation

/-! Alternating comparisons in the finite DNF model. For the
regular-input separation see Projection.alternating_separation. -/
namespace Cost
open Index
variable {l : Nat}

/-- All three forms recognize the same costs up to boundedness on
arbitrary sets of inputs. The conversions are uniform in the machine.
The first two equivalences hold even at each individual threshold. -/
theorem alternating_comparisons :
    (∀ (T : STree l) t k, (AlternatingS.embed T).high t k ↔ T.high t k) ∧
    (∀ (A : AlternatingS l) t k, A.dual.low t k ↔ ¬ A.high t k) ∧
    (∀ (B : AlternatingB l) (X : InputTree l → Prop),
      (∃ b, ∀ t, X t → B.low t b) ↔ ∃ k, ∀ t, X t → ¬ B.convert.high t k) := by
  refine ⟨AlternatingS.embed_iff,AlternatingS.dual_iff,fun B X => ?_⟩
  obtain ⟨_,_,u,d⟩ := B.polynomial
  exact ⟨fun ⟨b,w⟩ => ⟨B.up b,fun t x => u b t (w t x)⟩,
    fun ⟨k,w⟩ => ⟨B.down k,fun t x => d k t (w t x)⟩⟩

end Cost
