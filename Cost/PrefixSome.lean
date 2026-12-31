import Cost.PrefixGenerated

namespace Cost.Prefix
open Index Index.Factor

variable {l : Nat}

theorem defense_on_generated (T : TreeTable l) {t : InputTree l} {n : Nat}
    (gen : Generated t n) : (Deactivate.defenseAut T).accepts t ↔ ∃ k, ¬ T.machine.high t k := by
  obtain ⟨root,next,label,h⟩ := gen
  let G : Deactivate.Generator l n := ⟨root,next,label⟩
  have eq : G.tree = t := funext h
  rw [← eq]
  exact Deactivate.regular_defense T G

/-- Decide whether the given S tree machine has a finite value at
some input, by testing the regular deactivation-defense language. -/
def someFinite (S : STree l) : Bool :=
  inhabitedTree (Deactivate.defenseAut S.tabulate)

theorem someFinite_iff (S : STree l) :
    someFinite S = true ↔ ∃ t : InputTree l, ∃ k, ¬ S.high t k := by
  rw [someFinite,inhabitedTree_iff]
  constructor
  · intro nonempty
    obtain ⟨t,_,accept,regular⟩ := regular_basis _ nonempty
    obtain ⟨k,small⟩ := (defense_on_generated S.tabulate regular).mp accept
    exact ⟨t,k,fun h => small ((S.tabulate_iff t k).mpr h)⟩
  · rintro ⟨t,k,small⟩
    let A := guidableComplement.build (Fixed.capAut S.tabulate k)
    have language (s : InputTree l) : A.accepts s ↔ ¬ S.high s k := by
      exact (guidableComplement.correct _ s).trans
        (not_congr ((Fixed.capAut_iff S.tabulate s k).trans (S.tabulate_iff s k)))
    obtain ⟨s,_,accept,regular⟩ := regular_basis A ⟨t,(language t).mpr small⟩
    exact ⟨s,(defense_on_generated S.tabulate regular).mpr
      ⟨k,fun h => (language s).mp accept ((S.tabulate_iff s k).mp h)⟩⟩

end Cost.Prefix
