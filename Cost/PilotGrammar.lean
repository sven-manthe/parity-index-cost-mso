import Cost.PilotSyntax
import Cost.BlockOrder

/-! A bounded grammar for validating numeric inputs. The bound is the
length of the proposed prefix word. This intentionally simple recognizer
serves to get total machines, without an efficiency claim. -/
namespace Cost.Computation.Grammar
open Pilot Index Syntax
variable {k : Nat}

def natoms (k : Nat) := (List.finRange k).map (fun i => (Sum.inr i : Var Empty k))

@[simp] theorem variable_mem (x : Var Empty k) : x ∈ natoms k := by
  cases x with
  | inl v => exact nomatch v
  | inr i => exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

def cross {A B C : Type} (f : A → B → C) (xs : List A) (ys : List B) :=
  xs.flatMap fun x => ys.map (f x)

theorem cross_mem {A B C : Type} (f : A → B → C) {xs : List A} {ys : List B}
    {x : A} {y : B} (a : x ∈ xs) (b : y ∈ ys) : f x y ∈ cross f xs ys :=
  List.mem_flatMap.mpr ⟨x,a,List.mem_map_of_mem b⟩

def regularStep (k : Nat) (ps : List (MSO Empty k)) (qs : List (MSO Empty (k+1))) :=
  let v := natoms k
  [MSO.bot] ++ v.map MSO.root ++ v.map MSO.singleton ++
    cross MSO.subset v v ++ cross (fun x y => MSO.child x false y) v v ++
    cross (fun x y => MSO.child x true y) v v ++ ps.map MSO.neg ++
    cross MSO.disj ps ps ++ cross MSO.conj ps ps ++ qs.map MSO.ex

def regular : Nat → (k : Nat) → List (MSO Empty k)
  | 0,_ => []
  | h+1,k => regularStep k (regular h k) (regular h (k+1))

def costStep (full : Bool) (k : Nat) (rs : List (MSO Empty k))
    (ps : List (Formula Empty k)) (qs : List (Formula Empty (k+1))) :=
  rs.map Formula.plain ++ (natoms k).map Formula.size ++
    cross Formula.disj ps ps ++ cross Formula.conj ps ps ++
    if full then qs.map Formula.ex ++ qs.map Formula.all else []

def cost (full : Bool) : Nat → (k : Nat) → List (Formula Empty k)
  | 0,_ => []
  | h+1,k => costStep full k (regular h k) (cost full h k) (cost full h (k+1))

theorem regular_mem (p : MSO Empty k) (h : Nat) (le : (ordinary p).length ≤ h) :
    p ∈ regular h k := by
  induction p generalizing h with
  | disj p q i j | conj p q i j =>
    cases h <;> simp only [ordinary,List.length_cons,List.length_append] at le
    · omega
    rename_i h
    have a := i h (by omega)
    have b := j h (by omega)
    simp only [regular,regularStep,List.mem_append]
    first | exact .inl (.inl (.inr (cross_mem _ a b))) | exact .inl (.inr (cross_mem _ a b))
  | neg p i | ex p i =>
    cases h <;> simp only [ordinary,List.length_cons] at le
    · omega
    rename_i h
    have a := i h (by omega)
    simp only [regular,regularStep,List.mem_append]
    first | exact .inr (List.mem_map_of_mem a) |
      exact .inl (.inl (.inl (.inr (List.mem_map_of_mem a))))
  | child x d y =>
    cases h <;> simp [ordinary] at le
    cases d <;> simp [regular,regularStep,cross]
  | _ => cases h <;> simp [ordinary] at le <;> simp [regular,regularStep,cross]

theorem cost_mem (p : Formula Empty k) (full : Bool) (h : Nat)
    (le : (word p).length ≤ h) (flat : full = true ∨ Blocks.flat p = true) :
    p ∈ cost full h k := by
  induction p generalizing h with
  | disj p q i j | conj p q i j =>
    cases h <;> simp only [word,List.length_cons,List.length_append] at le
    · omega
    rename_i h
    simp only [Blocks.flat,Bool.and_eq_true] at flat
    have a := i h (by omega) (flat.imp id And.left)
    have b := j h (by omega) (flat.imp id And.right)
    simp only [cost,costStep,List.mem_append]
    first | exact .inl (.inl (.inr (cross_mem _ a b))) | exact .inl (.inr (cross_mem _ a b))
  | ex p i | all p i =>
    cases h <;> simp only [word,List.length_cons] at le
    · omega
    rename_i h
    have a := i h (by omega) (Or.inl (flat.resolve_right (by simp [Blocks.flat])))
    simp [Blocks.flat] at flat
    simp [cost,costStep,flat]
    subst full
    simp [a]
  | plain p =>
    cases h <;> simp [word] at le
    rename_i h
    simp [cost,costStep,regular_mem p h le]
  | size _ => cases h <;> simp [word] at le <;> simp [cost,costStep]

theorem cost_flat (p : Formula Empty k) (h : Nat) (mem : p ∈ cost false h k) :
    Blocks.flat p = true := by
  induction h generalizing p with
  | zero => simp [cost] at mem
  | succ h ih =>
    simp only [cost,costStep,cross,Bool.false_eq_true,ite_false,List.append_nil,
      List.mem_append,List.mem_map,List.mem_flatMap] at mem
    rcases mem with ((⟨q,_,rfl⟩|⟨q,_,rfl⟩)|⟨a,u,b,v,rfl⟩)|⟨a,u,b,v,rfl⟩
    · rfl
    · rfl
    · simp [Blocks.flat,ih a u,ih b v]
    · simp [Blocks.flat,ih a u,ih b v]

end Cost.Computation.Grammar
