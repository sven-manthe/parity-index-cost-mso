import Cost.PilotComparison
import Cost.PilotDecision

/-! Limitedness on scoped open formulas. The arity carried by the
code is part of the input, even when some variables are unused. -/
namespace Cost.Computation
open Pilot Pilot.Finite Syntax
open scoped Classical

variable {k : Nat}

def openCode (p : Formula Empty k) := pair k (code p)

def LimitedAt (p : Formula Empty k) (b : Nat) :=
  ∀ t, (∃ c, sat p c t) → sat p b t

def Limited (p : Formula Empty k) := ∃ b, LimitedAt p b

def limitedFragment (l : List Bool) (z : Nat) :=
  ∃ (k : Nat) (p : Formula Empty k), openCode p = z ∧ Blocks.InOrder l p ∧ Limited p

theorem limitedFragment_code (l : List Bool) {p : Formula Empty k} (h : Blocks.InOrder l p) :
    limitedFragment l (openCode p) ↔ Limited p := by
  constructor
  · rintro ⟨j,q,eq,_,g⟩
    obtain ⟨rfl,u⟩ := pair_eq.mp eq
    exact code_inj u ▸ g
  · exact fun g => ⟨_,p,rfl,h,g⟩

variable {X : Type 1} {e : X → Store} {n : Nat} {z : X → Nat}

/-- Check the arity, the whole code and the prefix before invoking a
test on typed inputs. This also handles a further numeric parameter. -/
theorem open_test (l : List Bool) (hz : Builds e n z)
    (Q : X → Prop)
    (dom : ∀ i, Q i → ∃ (k : Nat) (p : Formula Empty k), openCode p = z i ∧ Blocks.InOrder l p)
    (test : ∀ {Y : Type 1} {d : Y → Store} {m : Nat} (a : Y → X), Access e n d m a →
      ∀ {j : Y → Nat} (p : ∀ i, Formula Empty (j i)), (∀ i, Blocks.InOrder l (p i)) →
      Builds d m j → Builds d m (fun i => code (p i)) → (∀ i, openCode (p i) = z (a i)) →
      Judges d m (fun i => Q (a i))) :
    Judges e n Q := by
  have check : Judges e n (fun i => pair (head (z i)) (tail (z i)) = z i) :=
    judge ((hz.head.pair hz.tail).equal hz) (by intro; simp)
  apply guarded (check.and (Grammar.order_program l hz.head hz.tail)) _ (by
    intro i yes
    obtain ⟨j,p,h,ok⟩ := dom i yes
    rw [← h]
    simp only [openCode,head,tail,select_pair]
    exact ⟨trivial,p,ok,rfl⟩)
  intro Y d m a inc good
  obtain ⟨p,h⟩ := Classical.axiomOfChoice (fun i => (good i).2)
  exact test a inc p (fun i => (h i).1) (inc hz.head)
    ((inc hz.tail).congr (fun i => (h i).2.symm)) (fun i => by
      rw [openCode,(h i).2]; exact (good i).1)

theorem limitedFragment_test (l : List Bool) (hz : Builds e n z)
    (test : ∀ {Y : Type 1} {d : Y → Store} {m : Nat} {k : Y → Nat}
      (p : ∀ i, Formula Empty (k i)), (∀ i, Blocks.InOrder l (p i)) →
      Builds d m k → Builds d m (fun i => code (p i)) → Judges d m (fun i => Limited (p i))) :
    Judges e n (fun i => limitedFragment l (z i)) := by
  apply open_test l hz _ (fun i ⟨j,p,g,h,_⟩ => ⟨j,p,g,h⟩)
  intro Y d m a _ j p ord arity input eq
  apply (test p ord arity input).congr
  intro i
  rw [← eq,limitedFragment_code l (ord i)]

end Cost.Computation
