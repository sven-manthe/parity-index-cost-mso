import Cost.MachineTwoNames

/-! Recursive constructor codes for the literal two-name matrices.
Iterating the contexts is a total computation of the Pilot model.
This gives reductions to actual syntax codes, not only to iteration
indices. -/
namespace Cost.Machine.Shape.Five
open Pilot

def Name.number : Name → Nat
  | .input => 0
  | .choice => 1
  | .query => 2
  | .path => 3
  | .size => 4

@[simp] theorem Name.injective (x y : Name) : x.number = y.number ↔ x = y := by
  cases x <;> cases y <;> decide

def FO.number : FO → Nat
  | .member n x => pair 0 (pair n.number x.toNat)
  | .successor d x y => pair 1 (pair d.toNat (pair x.toNat y.toNat))
  | .neg a => pair 2 a.number
  | .conj a b => pair 3 (pair a.number b.number)
  | .ex x a => pair 4 (pair x.toNat a.number)

theorem FO.injective (F G : FO) : F.number = G.number ↔ F = G := by
  have bit (x y : Bool) : x.toNat = y.toNat ↔ x = y := by cases x <;> cases y <;> decide
  induction F generalizing G with
  | member | successor => cases G <;> simp [number,pair_eq,bit]
  | neg a ih | ex _ a ih => cases G <;> simp [number,pair_eq,bit,ih]
  | conj a b i j => cases G <;> simp [number,pair_eq,i,j]

variable {X : Type} {e : X → Store} {n : Nat}

theorem insert_build (K : Template) (F : X → Bool → FO)
    (build : ∀ i, Builds e n (fun x => (F x i).number)) :
    Builds e n (fun x => (K.insert (F x)).number) := by
  induction K with
  | hole i => exact build i
  | neg _ ih => exact (constant 2).pair ih
  | conj A _ ih => exact (constant 3).pair ((constant A.number).pair ih)
  | ex i _ ih => exact (constant 4).pair ((constant i.toNat).pair ih)

def bothNumbers (F : Bool → FO) := pair (F false).number (F true).number

theorem numbers_build (C : Bool → Template) (B : Bool → FO)
    {f : X → Nat} (h : Builds e n f) :
    Builds e n (fun x => bothNumbers (iterateTemplate C B (f x))) := by
  let seq := fun (_ : X) (k : Nat) => bothNumbers (iterateTemplate C B k)
  apply bounded seq h (constant (bothNumbers B))
  intro k _
  let stage : Iter f → Bool → FO := fun z => iterateTemplate C B z.2.1.val
  have prev := iter_acc (e := e) (n := n) (g := f) k seq
  have each (i) : Builds (inputAt e n k f seq) (k+3) (fun z => (stage z i).number) := by
    cases i
    · simpa only [stage,seq,bothNumbers,Sim.head_pair] using prev.head
    · simpa only [stage,seq,bothNumbers,Sim.tail_pair] using prev.tail
  exact (insert_build (C false) stage each).pair (insert_build (C true) stage each)

def expand (Φ : Template) (C : Bool → Template) (B : Bool → FO) (x : Nat) :=
  Φ.insert (iterateTemplate C B x)

theorem expand_build (Φ : Template) (C : Bool → Template) (B : Bool → FO)
    {f : X → Nat} (h : Builds e n f) :
    Builds e n (fun x => (expand Φ C B (f x)).number) := by
  have prev := numbers_build C B h
  apply insert_build Φ (fun x => iterateTemplate C B (f x))
  intro i
  cases i
  · simpa only [bothNumbers,Sim.head_pair] using prev.head
  · simpa only [bothNumbers,Sim.tail_pair] using prev.tail

theorem expand_computable (Φ : Template) (C : Bool → Template) (B : Bool → FO) :
    Computable (fun x => (expand Φ C B x).number) := by
  have id : Builds (fun x _ => x) 1 (fun x => x) := proj (i := 0) (by decide)
  exact (expand_build Φ C B id).machine

end Cost.Machine.Shape.Five
