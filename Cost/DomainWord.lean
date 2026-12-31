import Cost.DomainWordParse
import Cost.DomainWordInverse
import Cost.DomainCountPump

/-! Appendix B, Lemma `dom:code`, word case. Both directions use
executable finite constructions. The stems for different letters may
have different lengths and need not form a prefix code. -/
namespace Index.Domain.Encoding.WordCode
variable {k l : Nat}

def Machine.HasIndex (A : Machine k) (a width : Nat) :=
  ∃ D : Machine k, D.inside a width ∧ ∀ w, D.accepts w ↔ A.accepts w

namespace Code
variable (C : Code k l) (A : Machine k) (P : Aut l)

def image : Aut l := (Forward.machine C A).aut

theorem image_iff (t : InputTree l) :
    (C.image A).accepts t ↔ ∃ w, A.accepts w ∧ C.encode w = t := by
  rw [image,Count.Spine.accepts_iff]
  constructor
  · rintro ⟨f,rfl,h⟩
    obtain ⟨p,steps⟩ := (Forward.traces_iff ..).mp h
    obtain ⟨w,ok,eq⟩ := Forward.parse steps
    exact ⟨w,ok,by rw [eq]; rfl⟩
  · rintro ⟨w,ok,rfl⟩
    exact ⟨C.trace w,rfl,(Forward.traces_iff ..).mpr (Forward.simulate w ok)⟩

/-- All expansions are represented by a total function. The recursive
description below uses only the common operation of filling a stem. -/
theorem image_expands (t : InputTree l) :
    (C.image A).accepts t ↔ ∃ w, A.accepts w ∧ C.Expands w t := by
  simp only [C.image_iff,C.expands_iff]

theorem inverse_spec {a width : Nat} (h : P.inside a width) :
    (C.inverse P).inside a width ∧
    ∀ w, (C.inverse P).accepts w ↔ P.accepts (C.encode w) :=
  ⟨C.inverse_inside P h,C.inverse_iff P⟩

/-- Injectivity is needed only for recovery of the original language,
not for either construction. -/
theorem image_reflects_index {a width : Nat} (inj : ∀ w v, C.encode w = C.encode v → w = v)
    (h : HasIndex (C.image A) a width) : A.HasIndex a width := by
  obtain ⟨B,range,e⟩ := h
  refine ⟨C.inverse B,C.inverse_inside _ range,fun w => ?_⟩
  rw [C.inverse_iff,e,C.image_iff]
  exact ⟨fun ⟨v,ok,eq⟩ => (inj v w eq) ▸ ok,fun ok => ⟨w,ok,rfl⟩⟩

end Code

/-- The two-state Büchi source used in the countability argument. -/
def infOnes : Machine 2 where
  states := 2
  initial _ := true
  priority q := if q = 1 then 2 else 1
  delta a _ r := decide (r = a)

theorem infOnes_iff (w : Stream 2) :
    infOnes.accepts w ↔ Round.Often (fun i => w i = 1) := by
  constructor
  · rintro ⟨p,_,step,par⟩
    change Nat → Fin 2 at p
    have e (i) : p (1+i) = w i := by
      rw [Nat.add_comm]; exact of_decide_eq_true (step i)
    have h := (Count.max_tail _ 1).mpr par
    change MaxEven (fun i => if p (1+i) = (1 : Fin 2) then 2 else 1) at h
    simp only [e] at h
    exact (Count.buchi_iff _).mp h
  · intro h
    let p : Nat → Fin 2 := fun n => Nat.casesOn (motive := fun _ => Fin 2) n 0 w
    refine ⟨p,rfl,fun i => decide_eq_true (show p (i+1) = w i by rfl),?_⟩
    have e (i) : p (1+i) = w i := by rw [Nat.add_comm]
    have good : MaxEven (fun i => if p (1+i) = (1 : Fin 2) then 2 else 1) := by
      simp only [e]
      exact (Count.buchi_iff _).mpr h
    exact (Count.max_tail _ 1).mp good

theorem infOnes_not_cobuchi : ¬ infOnes.HasIndex 0 1 := by
  rintro ⟨A,range,eq⟩
  let digit (b : Bool) : Fin 2 := if b then 1 else 0
  apply Count.WordCode.word_lower_bound (n := A.states) (fun q => A.initial q)
    (fun q b r => A.delta (digit b) q r) (fun q _ _ => A.priority q ≠ 0)
  intro w
  have digit_iff (b : Bool) : digit b = 1 ↔ b = true := by cases b <;> decide
  have spec : Count.WordCode.Inf w ↔ A.accepts (fun i => digit (w i)) := by
    rw [eq,infOnes_iff]
    simp only [digit_iff,Count.WordCode.Inf]
  rw [spec]
  constructor
  · rintro ⟨p,init,step,e,even,often,N,bound⟩
    obtain ⟨j,_,hj⟩ := often 0
    change A.priority (p j) = e at hj
    have := range (p j)
    exact ⟨p,init,step,N,fun i hi ne => ne (by have a : A.priority (p i) ≤ e := bound i hi; omega)⟩
  · rintro ⟨p,init,step,N,after⟩
    have zero (i) (hi : N ≤ i) : A.priority (p i) = 0 :=
      Classical.byContradiction (after _ hi)
    exact ⟨p,init,step,0,rfl,fun n => ⟨N+n,by omega,zero _ (by omega)⟩,N,
      fun i hi => Nat.le_of_eq (zero i hi)⟩

theorem Code.infOnes_image (C : Code 2 l) (inj : ∀ w v, C.encode w = C.encode v → w = v) :
    ¬ HasIndex (C.image infOnes) 0 1 :=
  fun h => infOnes_not_cobuchi (C.image_reflects_index _ inj h)

end Index.Domain.Encoding.WordCode
