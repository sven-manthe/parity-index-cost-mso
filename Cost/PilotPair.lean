import Cost.PilotDomain

/-! Upper and lower bounds on unrestricted input codes. The same
reduction witnesses both lower bounds and produces everywhere finite
costs with a single free set. -/
namespace Cost.Computation
open Pilot Pilot.Finite Index Syntax Machine Machine.Shape.Five

theorem domain_test (F J : FO) {X : Type 1} {e : X → Store} {n} {z b c : X → Nat}
    (hz : Builds e n z) (hb : Builds e n b) (hc : Builds e n c) :
    Judges e n (fun x => Parse.testDom F J (z x) (b x) (c x) = true) := by
  let m L x := masked L (Parse.parse (z x))
  have ok := point_test (m F) (m J) (masked_build F hz) (masked_build J hz) hb hc
  apply ((judge (parse_valid hz) (fun _ => Iff.rfl)).and ok).congr
  intro x
  simp only [Parse.testDom,Bool.and_eq_true,Parse.implication_iff,m,masked_point]

theorem domain_pi (F J : FO) :
    PiTwo (External.DomCode F J) ∧ PiTwo (External.EqCode F J) := by
  constructor
  · exact ⟨_,decide3 _ (fun h b c => domain_test F J h b c),Parse.dom_iff F J⟩
  · refine ⟨_,decide3 _ ?_,Parse.both_iff F J⟩
    intro X e n z b c h u v
    exact ((domain_test F J h u v).and (domain_test J F h u v)).congr
      (fun _ => by simp only [Parse.testBoth,Bool.and_eq_true])

theorem domain_complete :
    ∃ F J, Closed F ∧ Closed J ∧ (∀ T, ∃ b, External.Value F T b ∧ External.Value J T b) ∧
      Complete PiTwo (External.DomCode F J) ∧ Complete PiTwo (External.EqCode F J) := by
  obtain ⟨F,J,c,d,g,h,_⟩ := External.hard_codes
  refine ⟨F,J,c,d,g,⟨(domain_pi F J).1,?_⟩,⟨(domain_pi F J).2,?_⟩⟩
  · intro R p
    obtain ⟨f,b,_,v,_⟩ := h R p
    exact ⟨f,b,v⟩
  · intro R p
    obtain ⟨f,b,_,_,v⟩ := h R p
    exact ⟨f,b,v⟩

def everywhere (p q : Formula Empty 1) :=
  ∀ t, ∃ b, sat p b t ∧ sat q b t

theorem source_pair :
    ∃ p q : Nat → Formula Empty 1, Unary (fun x => instanceCode (p x) (q x)) ∧
      ∀ x, everywhere (p x) (q x) ∧ (dominates (p x) (q x) ↔ Sim.all x) ∧
        (equivalent (p x) (q x) ↔ Sim.all x) := by
  obtain ⟨F,J,Φ,K,B,_,_,fin,h⟩ := External.source_codes
  let D := expand Φ K B
  have id : Unary (fun x => x) := proj (i := 0) (by decide)
  have ex := expand_build Φ K B id
  have m (F : FO) : Unary (fun x => code (masked F (D x))) := by
    have u := translate_unary (g := fun z => code (masked F (Parse.parse z))) ex
      (fun h => masked_build F h)
    simpa only [Parse.roundtrip] using u
  refine ⟨fun x => masked F (D x),fun x => masked J (D x),
    (constant 1).pair ((m F).pair (m J)),fun x => ?_⟩
  obtain ⟨cl,d,r⟩ := h x
  refine ⟨?_,?_,?_⟩
  · intro t
    obtain ⟨b,v,w⟩ := fin (fun u => t u 0)
    exact ⟨b,(masked_iff ..).mpr (.inr v),(masked_iff ..).mpr (.inr w)⟩
  · exact (masked_dom ..).trans ((External.dom_code _ _ _ cl).symm.trans d)
  · exact (and_congr (masked_dom ..) (masked_dom ..)).trans
      ((External.eq_code _ _ _ cl).symm.trans r)

theorem comparison_hard (R : Problem) (g : PiTwo R) :
    ∃ p q : Nat → Formula Empty 1, Computable (fun x => instanceCode (p x) (q x)) ∧
      ∀ x, everywhere (p x) (q x) ∧ (dominates (p x) (q x) ↔ R x) ∧
        (equivalent (p x) (q x) ↔ R x) := by
  obtain ⟨p,q,m,h⟩ := source_pair
  obtain ⟨Q,dec,r⟩ := g
  obtain ⟨a,test⟩ := Sim.tag dec
  have id : Unary (fun x => x) := proj (i := 0) (by decide)
  have built := Projection.DomainCode.compose (f := fun x => x) (pair a) ((constant a).pair id) m
  refine ⟨fun x => p (pair a x),fun x => q (pair a x),built.machine,fun x => ?_⟩
  obtain ⟨f,d,e⟩ := h (pair a x)
  have hit : Sim.all (pair a x) ↔ R x := (forall_congr' (test x)).trans (r x).symm
  exact ⟨f,d.trans hit,e.trans hit⟩

theorem domination_complete : Complete PiTwo domination := by
  refine ⟨domination_pi,fun R g => ?_⟩
  obtain ⟨p,q,m,h⟩ := comparison_hard R g
  exact ⟨_,m,fun x => (dom_code ..).trans (h x).2.1⟩

theorem equivalence_complete : Complete PiTwo equivalence := by
  refine ⟨equivalence_pi,fun R g => ?_⟩
  obtain ⟨p,q,m,h⟩ := comparison_hard R g
  exact ⟨_,m,fun x => (equiv_code ..).trans (h x).2.2⟩

end Cost.Computation
