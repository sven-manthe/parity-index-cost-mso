import Cost.CompareCodes
import Cost.MachineFiberHard

/-! Upper tests on the same numeric codes as the reductions.
The tests are Lean programs returning Bool. The many-one reductions
and the diagonal exclusions quantify over Pilot programs. -/
namespace Cost.Syntax.Parse
open Cost.Machine Cost.Machine.Shape.Five
open External

theorem dom_iff (F J : FO) (z : Nat) :
    DomCode F J z ↔ ∀ b, ∃ c, testDom F J z b c = true := by
  constructor
  · rintro ⟨D,cl,rfl,yes⟩ b
    obtain ⟨c,h⟩ := yes b
    exact ⟨c,Bool.and_eq_true_iff.mpr ⟨(valid_iff _).mpr ⟨D,cl,rfl⟩,by
      rw [roundtrip,implication_iff]; exact h⟩⟩
  · intro test
    obtain ⟨D,cl,rfl⟩ := (valid_iff z).mp (Bool.and_eq_true_iff.mp (test 0).choose_spec).1
    refine ⟨D,cl,rfl,fun b => ?_⟩
    obtain ⟨c,h⟩ := test b
    have e := (Bool.and_eq_true_iff.mp h).2
    rw [roundtrip,implication_iff] at e
    exact ⟨c,e⟩

theorem both_iff (F J : FO) (z : Nat) :
    EqCode F J z ↔ ∀ b, ∃ c, testBoth F J z b c = true := by
  constructor
  · rintro ⟨D,cl,rfl,d,e⟩ b
    obtain ⟨c,h⟩ := d b
    obtain ⟨k,g⟩ := e b
    have ok := (valid_iff D.number).mpr ⟨D,cl,rfl⟩
    exact ⟨max c k,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨ok,by rw [roundtrip,implication_iff]; exact fun t a s => Value.mono (Nat.le_max_left _ _) (h t a s)⟩,
       Bool.and_eq_true_iff.mpr ⟨ok,by rw [roundtrip,implication_iff]; exact fun t a s => Value.mono (Nat.le_max_right _ _) (g t a s)⟩⟩⟩
  · intro test
    have d := (dom_iff F J z).mpr (fun b =>
      ⟨(test b).choose,(Bool.and_eq_true_iff.mp (test b).choose_spec).1⟩)
    have e := (dom_iff J F z).mpr (fun b =>
      ⟨(test b).choose,(Bool.and_eq_true_iff.mp (test b).choose_spec).2⟩)
    obtain ⟨D,cl,rfl,yes⟩ := d
    exact ⟨D,cl,rfl,yes,(dom_code _ _ _ cl).mp e⟩

theorem sentence_codes :
    (∀ R, SigmaOne R → ∃ f, Computable f ∧ (∀ y, IsCode (f y)) ∧ ∀ y, Holds (f y) ↔ R y) ∧
    (∀ z, Holds z ↔ ∃ b, test z b = true) ∧
    ¬ DecidableProblem Holds ∧ ¬ SigmaOne (fun z => ¬ Holds z) :=
  ⟨codes.1,holds_iff,codes.2⟩

theorem comparison_codes :
    ∃ F J, Closed F ∧ Closed J ∧ (∀ T, ∃ b, Value F T b ∧ Value J T b) ∧
      (∀ R, PiTwo R → ∃ f, Computable f ∧ (∀ i, IsCode (f i)) ∧
        (∀ i, DomCode F J (f i) ↔ R i) ∧ (∀ i, EqCode F J (f i) ↔ R i)) ∧
      (∀ z, DomCode F J z ↔ ∀ b, ∃ c, testDom F J z b c = true) ∧
      (∀ z, EqCode F J z ↔ ∀ b, ∃ c, testBoth F J z b c = true) ∧
      ¬ DecidableProblem (DomCode F J) ∧ ¬ DecidableProblem (EqCode F J) ∧
      ¬ SigmaOne (DomCode F J) ∧ ¬ SigmaOne (EqCode F J) := by
  obtain ⟨F,J,h,g,finite,reduce,d,e⟩ := hard_codes
  exact ⟨F,J,h,g,finite,reduce,dom_iff F J,both_iff F J,
    fun dec => d (Sim.sigma_of_decider dec).1,fun dec => e (Sim.sigma_of_decider dec).1,d,e⟩

end Cost.Syntax.Parse
