import Cost.GenericFour

/-! Place the ordinary matrix and size atom under their four literal
blocks in the common scoped Formula syntax. -/
namespace Cost.Generic
open Index Index.Factor
open Cost.Syntax

namespace Coordinates

def old {n : Nat} : (k : Nat) → Fin n → Fin (n+k)
  | 0,i => i
  | k+1,i => (old k i).succ

def fresh {n : Nat} : {k : Nat} → Fin k → Fin (n+k)
  | 0,i => Fin.elim0 i
  | _k+1,i => Fin.cases 0 (fun j => (fresh j).succ) i

@[simp] theorem append_old {V : Type} {n k : Nat} (f : Var Empty n → V) (g : Fin k → V)
    (i : Fin n) : Blocks.append f g (.inr (old k i)) = f (.inr i) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (fun j => g j.succ)

@[simp] theorem append_fresh {V : Type} {n k : Nat} (f : Var Empty n → V) (g : Fin k → V)
    (i : Fin k) : Blocks.append f g (.inr (fresh i)) = g i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun j => g j.succ) i

def coord {x y r z : Nat} : Four.Names x y r z → Fin (0+x+y+r+z)
  | .inl i => old z (old r (old y (fresh i)))
  | .inr (.inl i) => old z (old r (fresh i))
  | .inr (.inr (.inl i)) => old z (fresh i)
  | .inr (.inr (.inr i)) => fresh i

@[simp] theorem naming_coord {x y r z : Nat} (i : Four.Names x y r z) :
    Blocks.naming x y r z (.inr (coord i)) = i := by
  rcases i with a|a|a|a <;> simp [Blocks.naming,coord]

end Coordinates

variable (G : Game) {x y : Nat} (joint : Four.Block x → Four.Block y → Fin G.letters)
  (D : MSO (Fin x) 0) (R : MSO (Fin x ⊕ Fin y) 0) (q : Fin G.states)

def body : Formula Empty (0+x+y+RowCount G+1) :=
  .conj (.plain (Blocks.change (theta G joint D R q)
    (Sum.elim (fun v => .inr (Coordinates.coord v)) Fin.elim0)))
    (.size (.inr (Coordinates.coord (markBit G))))

def sentence : Formula.Closed :=
  Blocks.wrap false x (Blocks.wrap true y (Blocks.wrap false (RowCount G)
    (Blocks.wrap true 1 (body G joint D R q))))

theorem sentence_order :
    Blocks.InOrder [false,true,false,true] (sentence G joint D R q) :=
  ⟨x,_,rfl,y,_,rfl,RowCount G,_,rfl,1,_,rfl,rfl⟩

private theorem body_iff (b : Nat) (t : Addr → Names G x y → Bool) :
    (body G joint D R q).eval b (fun u => t u ∘ Blocks.naming x y (RowCount G) 1) ↔
      (matrix G joint D R q).eval b t := by
  simp only [body,matrix,Formula.eval,Matrix.eval,Blocks.change_iff,Function.comp_apply,
    Coordinates.naming_coord]
  apply and_congr_left
  intro _
  apply iff_of_eq
  congr 1
  funext u i
  cases i with
  | inl v => exact congrArg (t u) (Coordinates.naming_coord v)
  | inr i => exact Fin.elim0 i

/-- The asserted game condition at each cap is expressed by the
literal universal, existential, universal, existential prefix. -/
theorem sentence_iff (b : Nat) :
    (sentence G joint D R q).eval b Formula.blank ↔
      ∀ t : Four.Sets x, D.eval (Formula.env ∘ t) →
        ∃ X : Four.Sets y, R.eval (Formula.env ∘ fun u => Sum.elim (t u) (X u)) ∧
          Game.Wins (fun u => joint (t u) (X u)) b ([],q) := by
  rw [four_iff G joint D R q b]
  simp only [sentence,Blocks.every_iff,Blocks.some_iff]
  apply forall_congr'
  intro T
  apply exists_congr
  intro X
  apply forall_congr'
  intro U
  apply exists_congr
  intro Z
  let t (u : Addr) := Four.combine (T u) (X u) (U u) (Z u)
  have e : (fun u => t u ∘ (Blocks.nil : Var Empty 0 → Names G x y)) = Formula.blank := by
    funext u i
    cases i with
    | inl i => exact Empty.elim i
    | inr i => exact Fin.elim0 i
  have layout :
      (fun u => t u ∘ Blocks.naming x y (RowCount G) 1) =
        Blocks.add (Blocks.add (Blocks.add (Blocks.add Formula.blank T) X) U) Z := by
    rw [Blocks.naming,Blocks.append_spec,Blocks.append_spec,Blocks.append_spec,
      Blocks.append_spec,e]
    rfl
  exact layout ▸ body_iff G joint D R q b t

end Cost.Generic

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Cost.Generic.sentence_iff] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
