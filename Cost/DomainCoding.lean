import Cost.DomainExpansion
import Cost.DomainImage
import Cost.DomainPreimage
import Cost.DomainWord
import Cost.DomainMixed

/-! Consequences of Lemma 33, including its application to the exact
witnesses cited in the proof. Only the transfer of a negative result
uses injectivity. -/
namespace Index.Domain.Encoding
variable {k l a w : Nat} {M : Map k l}

def Map.Injective (M : Map k l) :=
  ∀ s v t, M.Expands s t → M.Expands v t → s = v

theorem image_reflects_index (A : Aut k) (padded : ∀ s, A.accepts s → M.Padded s)
    (inj : M.Injective) (even : ∃ e, a ≤ e ∧ e ≤ a+w ∧ e%2=0)
    (idx : HasIndex (image M A) a w) : HasIndex A a w := by
  obtain ⟨B,h,eq⟩ := idx
  obtain ⟨range,spec⟩ := preimage_spec M B a w h even
  refine ⟨_,range,fun s => ?_⟩
  rw [spec]
  constructor
  · rintro ⟨t,code,ok⟩
    obtain ⟨v,hv,mem⟩ := (image_iff ..).mp ((eq t).mp ok)
    rwa [inj s v t code hv]
  · intro ok
    obtain ⟨t,code⟩ := M.total (padded s ok)
    exact ⟨t,code,(eq t).mpr ((image_iff ..).mpr ⟨s,code,ok⟩)⟩

open Challenge

theorem hierarchy_image {M : Map (w+1) l} (absent : M.stop = none) (inj : M.Injective)
    (small : a ≤ 1) (pos : 1 ≤ w) :
    ¬ HasIndex (image M (hierarchy a w)) a w := by
  apply mt (image_reflects_index _ _ inj _) (hierarchy_strict _ _ small (by omega))
  · intro s _ z t h; rw [absent] at h; contradiction
  · by_cases h : a = 0
    · exact ⟨0,by omega,by omega,rfl⟩
    · exact ⟨2,by omega,by omega,rfl⟩

theorem mixed_image {M : Map 3 l} {stop : Fixed l} (e : M.stop = some (2,stop))
    (inj : M.Injective) : ¬ HasIndex (image M Mixed.aut) 0 2 := by
  apply mt (image_reflects_index _ _ inj ⟨0,by decide,by decide,rfl⟩) Mixed.strict
  intro t h z s eq
  rw [e] at eq
  cases eq
  exact (Mixed.restrict h).1

end Index.Domain.Encoding
