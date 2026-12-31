import Cost.PilotOrder

/-! All numeric inputs, including malformed ones. The fixed-cap
machine is uniform in the code and the bound, with no restriction
on alternation depth. -/
namespace Cost.Computation
open Pilot Pilot.Finite Index Syntax
open scoped Classical
variable {X : Type 1} {e : X → Store} {n : Nat}
    {z b : X → Nat}

def atCap (z b : Nat) := ∃ p : Formula.Closed, code p = z ∧ p.eval b Formula.blank
def finite (z : Nat) := ∃ p : Formula.Closed, code p = z ∧ Embed.Finite p

def fragment (l : List Bool) (z : Nat) :=
  ∃ p : Formula.Closed, code p = z ∧ Blocks.InOrder l p ∧ Embed.Finite p

theorem atCap_code (p : Formula.Closed) (b : Nat) :
    atCap (code p) b ↔ p.eval b Formula.blank := by
  constructor
  · rintro ⟨q,h,g⟩
    exact code_inj h ▸ g
  · exact fun g => ⟨p,rfl,g⟩

theorem finite_code (p : Formula.Closed) : finite (code p) ↔ Embed.Finite p := by
  constructor
  · rintro ⟨q,h,g⟩
    exact code_inj h ▸ g
  · exact fun g => ⟨p,rfl,g⟩

theorem fragment_code (l : List Bool) {p : Formula.Closed} (h : Blocks.InOrder l p) :
    fragment l (code p) ↔ Embed.Finite p := by
  constructor
  · rintro ⟨q,g,_,f⟩
    exact code_inj g ▸ f
  · exact fun g => ⟨p,rfl,h,g⟩

theorem cap_test (input : Builds e n z) (cap : Builds e n b) :
    Judges e n (fun x => atCap (z x) (b x)) := by
  apply guarded (Grammar.validTest (constant 0) input) _ (by
    rintro x ⟨p,h,_⟩
    exact ⟨p,h⟩)
  intro Y d m g incl good
  obtain ⟨p,h⟩ := Classical.axiomOfChoice good
  refine (closedTest p ((incl input).congr (fun y => (h y).symm)) (incl cap)).congr ?_
  intro y
  rw [← h y,atCap_code]

theorem cap_machine : Machine.Decides (fun z _ b => atCap z b) :=
  decide3 _ (fun h _ c => cap_test h c)

theorem finite_sigma : Machine.SigmaOne finite := by
  refine ⟨_,cap_machine,fun z => ?_⟩
  exact ⟨fun ⟨p,h,b,t⟩ => ⟨b,p,h,t⟩,fun ⟨b,p,h,t⟩ => ⟨p,h,b,t⟩⟩

theorem fragment_sigma (l : List Bool) : Machine.SigmaOne (fragment l) := by
  refine ⟨fun z _ b => Grammar.ordered l 0 z ∧ atCap z b,decide3 _ ?_,fun z => ?_⟩
  · intro Y d n z j k input _ cap
    exact (Grammar.order_program l (constant 0) input).and (cap_test input cap)
  · constructor
    · rintro ⟨p,rfl,h,b,g⟩
      exact ⟨b,⟨p,h,rfl⟩,p,rfl,g⟩
    · rintro ⟨b,⟨p,h,rfl⟩,g⟩
      exact ⟨p,rfl,h,b,(atCap_code ..).mp g⟩

end Cost.Computation
