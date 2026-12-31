import Index.Inclusion
import Index.Pump
import Index.Source
import Index.CapAut

/-! The guide reduction and the modular separation test. A separator
can have any finite number of states and uses only priorities from lo
through lo+w. X and Y need not be disjoint for the test to be correct. -/
namespace Index
open Factor

variable {l : Nat}
def Separates (X Y : Aut l) (lo w : Nat) (B : Aut l) :=
  B.inside lo w ∧ (∀ t, X.accepts t → B.accepts t) ∧ (∀ t, B.accepts t → ¬Y.accepts t)

def Separable (X Y : Aut l) (lo w : Nat) := ∃ B, Separates X Y lo w B

namespace Aut
variable {A B : Aut l}

/-- A single guide works for every accepting run on every input.
The factor bound counts pairs of states, independently of the tree. -/
theorem guide_bound {q : A.Q} (guide : A.Guidable) (initial : A.initial q)
    {lo w : Nat} (bounds : B.inside lo w) (sub : ∀ t, B.accepts t → A.accepts t)
    (t : InputTree l) (acc : B.accepts t) :
    EveWins (G := A.game lo w) t ([],q) (A.states * B.states) := by
  obtain ⟨start,_,uniq,all⟩ := guide
  obtain ⟨g,init,ok⟩ := all B sub
  obtain ⟨β,good⟩ := acc
  obtain ⟨α,follows⟩ := exists_guided g t β
  have root : α [] = q := follows.1.trans (init.trans (uniq q initial).symm)
  exact A.win_of_runs B (ok t α β good follows) good bounds root
    (fun path src tgt => pumping ok good follows path src tgt)

end Aut

namespace Complement
variable (C : Complement) (X Y : Aut l) (lo w : Nat)

def candidate (Y : Aut l) (lo w h : Nat) :=
  capAut ((C.build Y).game lo w) (C.start Y) h

theorem candidate_iff (h : Nat) (t : InputTree l) :
    (C.candidate Y lo w h).accepts t ↔
      EveWins (G := (C.build Y).game lo w) t ([],C.start Y) h :=
  cap_iff ((C.build Y).binary lo w t) _ _

theorem candidate_disjoint (h : Nat) (t : InputTree l)
    (acc : (C.candidate Y lo w h).accepts t) : ¬Y.accepts t :=
  (C.correct Y t).mp ((C.build Y).of_win (C.initial Y) ((C.candidate_iff Y lo w h t).mp acc))

theorem candidate_sound (h : Nat) (sub : ∀ t, X.accepts t → (C.candidate Y lo w h).accepts t) :
    Separates X Y lo w (C.candidate Y lo w h) :=
  ⟨cap_inside _ _ _,sub,C.candidate_disjoint Y lo w h⟩

/-- Only the forbidden language needs to be regular in the guide reduction. -/
theorem reduction_on (L : InputTree l → Prop) :
    (∃ B : Aut l, B.inside lo w ∧ (∀ t, L t → B.accepts t) ∧
      ∀ t, B.accepts t → ¬Y.accepts t) ↔
    ∃ h, ∀ t, L t → EveWins (G := (C.build Y).game lo w) t ([],C.start Y) h := by
  constructor
  · rintro ⟨B,range,pos,neg⟩
    refine ⟨(C.build Y).states * B.states,fun t inX => ?_⟩
    exact Aut.guide_bound (C.guides Y) (C.initial Y) range
      (fun s inB => (C.correct Y s).mpr (neg s inB)) t (pos t inX)
  · rintro ⟨h,ok⟩
    exact ⟨C.candidate Y lo w h,cap_inside _ _ _,
      fun t inX => (C.candidate_iff Y lo w h t).mpr (ok t inX),C.candidate_disjoint Y lo w h⟩

theorem reduction :
    Separable X Y lo w ↔ rootBounded ((C.build Y).game lo w) (C.start Y) X :=
  C.reduction_on Y lo w X.accepts
end Complement

/-- The operations instantiated in Index.Reduction. -/
structure Library where
  complement : Complement
  words : WordConversion
  domination : Domination

namespace Library
variable (L : Library) (X Y : Aut l) (lo w : Nat)

def separationTest : Bool :=
  bounded L.words L.domination ((L.complement.build Y).game lo w) (L.complement.start Y) X

theorem separation_iff :
    L.separationTest X Y lo w = true ↔ Separable X Y lo w :=
  (bounded_iff ..).trans (L.complement.reduction X Y lo w).symm

end Library
end Index
