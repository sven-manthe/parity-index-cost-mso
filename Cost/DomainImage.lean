import Cost.DomainImageBuild
import Cost.DomainImageDecode

/-! Lemma 33, tree case, forward image. The executable image automaton
is defined in DomainImageMachine. The statement restricts the source
language to correctly padded inputs when a stop is present. -/
namespace Index.Domain.Encoding
open Factor Image
variable {l k : Nat}

theorem image_iff (M : Map k l) (A : Aut k) (t : InputTree l) :
    (image M A).accepts t ↔ ∃ s, M.Expands s t ∧ A.accepts s := by
  rw [Image.accepts]
  constructor
  · rintro ⟨q,p,init,rfl,ok,fair⟩
    obtain ⟨r,h,rfl⟩ := unwrap ok
    obtain ⟨v,e,rfl⟩ := Vertex.choose h
    have root : A.initial v.state := by rw [e]; exact init
    exact ⟨_,aligned_expands v.align v.pad,v.accepted root ((fair_wrap ..).mp fair)⟩
  · rintro ⟨s,h,ρ,ok⟩
    obtain ⟨r,e,out⟩ := build ρ h
    refine ⟨ρ [],_,ok.1.1,out,⟨?_,fun n => wrap_safe _ (valid e ok h.1 n [])⟩,?_⟩
    · rw [root_wrap,aligned_root e]; rfl
    · exact (fair_wrap ..).mpr ((fair_iff e).mpr fun δ _ => ok.2 δ)

end Index.Domain.Encoding
