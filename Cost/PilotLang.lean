import Cost.PilotWrite
import Cost.FixedDecision

/-! A bit vector of arbitrary length as the input alphabet for uniform
formula compilation. Vector index zero is the most recently bound set. -/
namespace Cost.Computation
open Index Index.Factor Pilot Pilot.Games Pilot.Tree.Joint
abbrev Bits (k : Nat) := Fin k → Bool
abbrev Track (k : Nat) := Addr → Bits k
def letters (k : Nat) : Listing (Bits k) := .arr k .bool
abbrev count (k : Nat) := (letters k).elems.length
def cons {k : Nat} (t : Track k) (s : Addr → Bool) : Track (k+1) :=
  fun u => Fin.cases (s u) (t u)
def read {k : Nat} (t : InputTree (count k)) : Track k := fun u => (letters k).read (t u)

variable {X : Type 1} {e : X → Store} {n : Nat} {k : X → Nat}

def Lang (e : X → Store) (n : Nat) {k : X → Nat} (P : ∀ x, Track (k x) → Prop) : Prop :=
  ∃ A : ∀ x, Table (count (k x)), Builds e n (fun x => table (A x)) ∧
    ∀ x t, (A x).accepts t ↔ P x (read t)

theorem present (h : Builds e n k) :
    Presents e n (fun x => letters (k x)) (fun _ => array Bool.toNat) := by
  refine ⟨?_,arrays (fun _ => Listing.bool.elems) (fun _ => Bool.toNat) (constant _) h⟩
  intro x a b eq
  funext i
  have E := (array_read Bool.toNat a i).symm.trans ((congrArg (fun z => Pilot.priority z i.val) eq).trans
    (array_read Bool.toNat b i))
  cases h : a i <;> cases g : b i <;> simp_all

variable {P Q : ∀ x, Track (k x) → Prop}

theorem Lang.congr (r : Lang e n P) (h : ∀ x t, P x t ↔ Q x t) : Lang e n Q := by
  obtain ⟨A,b,g⟩ := r
  exact ⟨A,b,fun x t => (g x t).trans (h x _)⟩

end Cost.Computation
