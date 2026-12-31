import Cost.AlternatingPrivate
import Cost.ProjectionConclusion

/-! The private game before coding the decoration as a set separates
alternating one-counter B-co-Büchi from all nondeterministic B-parity
machines, even for equivalence on regular inputs only. -/
namespace Cost
open Index Index.Factor

structure AlternatingB.Representative {l : Nat} (A : AlternatingB l) (B : BTree l) : Prop where
  up : ∀ b, ∃ k, ∀ t, (∃ n, Generated t n) → A.low t b → B.low t k
  down : ∀ k, ∃ b, ∀ t, (∃ n, Generated t n) → B.low t k → A.low t b

namespace Projection
open Code
variable {l w : Nat} (F : Source l w)

def decorations (w : Nat) := Listing.arr w Listing.bool
def jointLetters (l w : Nat) := (Listing.fin l).prod (decorations w)

def decorate (x : Fin l) (d : Decoration w) : (jointLetters l w).Id :=
  letI : DecidableEq (Decoration w) := (Listing.fin _).decFunc
  (jointLetters l w).code (x,d)

theorem read_decorate (x : Fin l) (d : Decoration w) :
    (jointLetters l w).read (decorate x d) = (x,d) := by
  letI : DecidableEq (Decoration w) := (Listing.fin _).decFunc
  exact Listing.read_code _ _

def Source.input (x : (jointLetters l w).Id) :=
  F.label ((jointLetters l w).read x).1 ((jointLetters l w).read x).2

def Source.alternating := F.game.alternating F.input F.root

theorem Source.alternating_iff (t : InputTree l) (D : Addr → Decoration w) (b : Nat) :
    F.alternating.low (join decorate t D) b ↔ F.privateCap t D b := by
  rw [alternating,Game.alternating_iff]
  simp only [input,join,read_decorate]
  rfl

theorem Source.alternating_finite (fallback : ∀ t D, ∃ b, F.privateCap t D b) :
    ∀ s, ∃ b, F.alternating.low s b := by
  intro s
  obtain ⟨b,h⟩ := fallback (fun u => ((jointLetters l w).read (s u)).1)
    (fun u => ((jointLetters l w).read (s u)).2)
  exact ⟨b,(F.game.alternating_iff F.input F.root s b).mpr h⟩

abbrev DecoratedB (l w : Nat) := BTree (jointLetters l w).elems.length

def forget (B : DecoratedB l w) := B.infimum (decorations w) decorate

/-- Select a regular decoration at a possibly larger cap. -/
theorem regular_private {t : InputTree l} {n b : Nat} (gen : Generated t n)
    (win : F.projectGame t b) :
    ∃ D, F.alternating.low (join decorate t D) (F.alternating.down (F.alternating.up b)) ∧
      ∃ j, Generated (join decorate t D) j := by
  let A := F.alternating
  let T := guidableComplement.build (Threshold.compile A.convert (A.up b))
  have eq (s) : T.accepts s ↔ ¬ A.convert.high s (A.up b) :=
    (guidableComplement.correct _ s).trans (not_congr (Threshold.compile_iff _ _ _))
  obtain ⟨_,_,u,d⟩ := A.polynomial
  obtain ⟨D,h⟩ := win
  obtain ⟨E,ok,reg⟩ := regular_section T (decorations w) decorate gen
    ⟨D,(eq _).mpr (u _ _ ((F.alternating_iff ..).mpr h))⟩
  exact ⟨E,d _ _ ((eq _).mp ok),reg⟩

theorem transfer_private {B : DecoratedB l w} (rep : F.alternating.Representative B) :
    Representative F (forget B).convert := by
  obtain ⟨_,_,u,d⟩ := (forget B).polynomial
  constructor
  · intro k
    let b := GameWord.down F.game F.root k
    obtain ⟨h,small⟩ := rep.up (F.alternating.down (F.alternating.up b))
    refine ⟨(forget B).up h,?_⟩
    rintro t ⟨n,gen⟩ low
    obtain ⟨D,win,reg⟩ := regular_private F gen (F.project_down low)
    exact u h t ((B.infimum_iff ..).mpr ⟨D,small _ reg win⟩)
  · intro k
    let h := (forget B).down k
    obtain ⟨b,small⟩ := rep.down h
    refine ⟨GameWord.up F.game F.root b,?_⟩
    rintro t ⟨n,gen⟩ low
    obtain ⟨D,win⟩ := (B.infimum_iff ..).mp (d _ _ low)
    obtain ⟨E,ok,reg⟩ := regular_section (B.capAut h) (decorations w) decorate gen
      ⟨D,(B.capAut_iff _ _).mpr win⟩
    exact F.project_up ⟨E,(F.alternating_iff ..).mp (small _ reg ((B.capAut_iff _ _).mp ok))⟩

theorem strict_private (no : ∀ S, ¬ Representative F S) (B : DecoratedB l w) :
    ¬ F.alternating.Representative B :=
  fun rep => no _ (transfer_private F rep)

attribute [local instance] tapeEq tapeInhabited

theorem alternating_separation :
    ∃ (l : Nat) (A : AlternatingB l), A.game.digits = 1 ∧ A.game.pairs = 0 ∧
      (∀ t, ∃ b, A.low t b) ∧ (∀ B : BTree l, ¬ A.Representative B) := by
  obtain ⟨p,m,_,h⟩ := projection_and_strictness
  exact ⟨_,(exampleSource p m).alternating,rfl,rfl,
    (exampleSource p m).alternating_finite (example_correct p m).fallback,
    strict_private _ h.nonrepresentation⟩

end Projection
end Cost
