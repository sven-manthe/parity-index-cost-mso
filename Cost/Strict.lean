import Cost.Section
import Cost.ProjectionHard
import Cost.ProjectionDecision

/-! Regular-only agreement suffices. At each finite cap we
first regularize the guessed bit, using the corresponding
threshold language. The two regular bits need not agree. -/
namespace Cost.Projection
open Index Index.Factor
open Code
variable {l w : Nat} (F : Source l w)

def bit (x : Fin l) (y : Bool) := (pairLetters l).code (x,y)

abbrev JointB (l : Nat) := BTree (pairLetters l).elems.length

structure JointRepresentative (B : JointB l) : Prop where
  up : ∀ k, ∃ b, ∀ t, (∃ n, Generated t n) → ¬ F.machine.high t k → B.low t b
  down : ∀ b, ∃ k, ∀ t, (∃ n, Generated t n) → B.low t b → ¬ F.machine.high t k

theorem regular_S {t : InputTree l} {n k : Nat}
    (reg : Generated t n) (small : F.project t k) :
    ∃ x, F.cap t x k ∧ ∃ j, Generated (paired t x) j := by
  let A := guidableComplement.build (Threshold.compile F.machine k)
  have eq (s) : A.accepts s ↔ ¬ F.machine.high s k :=
    (guidableComplement.correct _ s).trans (not_congr (Threshold.compile_iff _ _ _))
  obtain ⟨x,h⟩ := small
  obtain ⟨y,hy,gen⟩ := regular_section A Listing.bool bit reg ⟨x,(eq _).mpr h⟩
  exact ⟨y,(eq _).mp hy,gen⟩

def projected (B : JointB l) := B.infimum Listing.bool bit

theorem regular_B {t : InputTree l} {n b : Nat} {B : JointB l}
    (reg : Generated t n) (small : (projected B).low t b) :
    ∃ x, B.low (paired t x) b ∧ ∃ j, Generated (paired t x) j := by
  obtain ⟨x,h⟩ := (B.infimum_iff ..).mp small
  obtain ⟨y,hy,gen⟩ := regular_section (B.capAut b) Listing.bool bit reg
    ⟨x,(B.capAut_iff _ _).mpr h⟩
  exact ⟨y,(B.capAut_iff _ _).mp hy,gen⟩

theorem transfer {B : JointB l} (rep : JointRepresentative F B) :
    Representative F (projected B).convert := by
  obtain ⟨_,_,u,d⟩ := (projected B).polynomial
  constructor
  · intro k
    obtain ⟨b,h⟩ := rep.up k
    refine ⟨(projected B).up b,?_⟩
    rintro t ⟨n,gen⟩ low
    obtain ⟨x,hx,reg⟩ := regular_S F gen low
    exact u b t ((B.infimum_iff ..).mpr ⟨x,h _ reg hx⟩)
  · intro k
    obtain ⟨b,h⟩ := rep.down ((projected B).down k)
    refine ⟨b,?_⟩
    rintro t ⟨n,gen⟩ low
    obtain ⟨x,hx,reg⟩ := regular_B (B := B) gen (d k t low)
    exact ⟨x,h _ reg hx⟩

theorem strict (no : ∀ S, ¬ Representative F S) (B : JointB l) : ¬ JointRepresentative F B :=
  fun rep => no _ (transfer F rep)

open Cost.Machine
attribute [local instance] tapeEq

/-- Only the rejection side of the uniform finite test is needed,
and only for the specific S machine obtained by projecting B. -/
theorem strict_fixed {p : List Pilot.Op} {m : Nat}
    (R : RowSource (TapeAlphabet p m) w) (ok : R.Correct (TM.alphabet p m))
    (negative : ¬ SigmaOne (fun x => ¬ Sentence (TM.system p m) x))
    (B : JointB (Machine.Shape.alphabet (TM.alphabet p m)).elems.length)
    (test : SigmaOne (fun x => ¬ boundedTest (p := p) (m := m) (projected B).convert x)) :
    ¬ JointRepresentative (concreteSource R) B :=
  fun rep => no_representation R ok negative test (transfer _ rep)

end Cost.Projection
