import Cost.DomainPreimageRead
import Cost.DomainPreimageWrite

/-! Appendix B, inverse images under binary context substitution.
This includes the access stem, arbitrary shared paths to the split,
and optional stops with compulsory padding. -/
namespace Index.Domain.Encoding
variable {k l : Nat} (M : Map k l) (A : Aut l) (a w : Nat)

theorem preimage_spec (range : A.inside a w) (even : ∃ e, a ≤ e ∧ e ≤ a+w ∧ e%2=0) :
    (preimage M A a w).inside a w ∧
    ∀ s, (preimage M A a w).accepts s ↔ ∃ t, M.Expands s t ∧ A.accepts t := by
  refine ⟨Preimage.inside M A a w even,fun s => ?_⟩
  constructor
  · intro h
    obtain ⟨r,run⟩ := (Preimage.runs ..).mp h
    exact Preimage.write M A a w s run
  · rintro ⟨t,exp,ok⟩
    exact Preimage.read M A a w range s exp ok

end Index.Domain.Encoding
