import Cost.ProjectionThreshold
import Index.Guide.Complement
import Index.Limit.Decide

namespace Cost.Projection
open Index
open Code
variable {l w : Nat}

/-- Guess one bit at each node, together with the whole pair of
successor states of the ordinary automaton. -/
def forgetBit (A : Aut (pairLetters l).elems.length) : Aut l where
  states := A.states
  initial := A.initial
  priority := A.priority
  delta x q a b := A.delta ((pairLetters l).code (x,false)) q a b ||
    A.delta ((pairLetters l).code (x,true)) q a b

theorem forgetBit_iff (A : Aut (pairLetters l).elems.length) (t : InputTree l) :
    (forgetBit A).accepts t ↔ ∃ X, A.accepts (paired t X) := by
  constructor
  · rintro ⟨ρ,⟨init,step⟩,par⟩
    let X u := !(A.delta ((pairLetters l).code (t u,false)) (ρ u)
      (ρ (u ++ [false])) (ρ (u ++ [true])))
    refine ⟨X,ρ,⟨init,?_⟩,par⟩
    intro u
    have choice := Bool.or_eq_true_iff.mp (step u)
    change A.delta ((pairLetters l).code (t u,X u)) (ρ u)
      (ρ (u ++ [false])) (ρ (u ++ [true])) = true
    unfold X
    rcases choice with h | h
    · simp only [h,Bool.not_true]
    · cases e : A.delta ((pairLetters l).code (t u,false)) (ρ u)
        (ρ (u ++ [false])) (ρ (u ++ [true])) <;> simp [e,h]
  · rintro ⟨X,ρ,⟨init,step⟩,par⟩
    refine ⟨ρ,⟨init,?_⟩,par⟩
    intro u
    have h := step u
    change A.delta ((pairLetters l).code (t u,X u)) (ρ u)
      (ρ (u ++ [false])) (ρ (u ++ [true])) = true at h
    change (A.delta ((pairLetters l).code (t u,false)) (ρ u) (ρ (u ++ [false])) (ρ (u ++ [true])) ||
      A.delta ((pairLetters l).code (t u,true)) (ρ u) (ρ (u ++ [false])) (ρ (u ++ [true]))) = true
    rw [Bool.or_eq_true]
    cases e : X u
    · exact .inl (e ▸ h)
    · exact .inr (e ▸ h)

variable (F : Source l w)

def Source.capAut (k : Nat) : Aut l :=
  forgetBit (guidableComplement.build (Threshold.compile F.machine k))

theorem Source.capAut_iff (k : Nat) (t : InputTree l) :
    (F.capAut k).accepts t ↔ F.project t k := by
  rw [Source.capAut,forgetBit_iff]
  apply exists_congr
  intro X
  rw [guidableComplement.correct,Threshold.compile_iff]
  rfl

/-- Fixed candidate bound test for an arbitrary parity domain,
including an ordinary deterministic safety domain. -/
def Source.boundTest (D : Aut l) (k : Nat) : Bool :=
  subsetTest guidableComplement Limit.trees.adapt D (F.capAut k)

theorem Source.boundTest_iff (D : Aut l) (k : Nat) :
    F.boundTest D k = true ↔ ∀ t, D.accepts t → F.project t k := by
  rw [Source.boundTest,subset_iff]
  simp only [Source.capAut_iff]

/-- Search up to a finite cutoff. The existence of a successful
cutoff is precisely the projected boundedness question. -/
def Source.boundSearch (D : Aut l) (n : Nat) : Bool :=
  (List.range (n+1)).any (F.boundTest D)

theorem Source.boundSearch_iff (D : Aut l) :
    (∃ n, F.boundSearch D n = true) ↔ ∃ k, ∀ t, D.accepts t → F.project t k := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨k,_,q⟩ := List.any_eq_true.mp h
    exact ⟨k,(F.boundTest_iff D k).mp q⟩
  · rintro ⟨k,h⟩
    exact ⟨k,List.any_eq_true.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_self _),
      (F.boundTest_iff D k).mpr h⟩⟩

end Cost.Projection
