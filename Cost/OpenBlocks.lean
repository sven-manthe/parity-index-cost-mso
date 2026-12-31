import Cost.Limited
import Cost.LimitedCode

/-! Free inputs stay fixed during all changes of threshold. -/
namespace Cost.Computation
open Index Index.Factor Syntax Syntax.Four Prefix

variable {x y z u : Nat}

def tailFormula (y z u : Nat) (r : Formula Empty (x+y+z+u)) : Formula Empty x :=
  Blocks.wrap false y (Blocks.wrap true z (Blocks.wrap false u r))

def freeNames (x y z u : Nat) : Var Empty (x+y+z+u) → Names x y z u :=
  Blocks.append (k := u) (Blocks.append (k := z) (Blocks.append (k := y)
    (fun j => .inl (variableIndex j)) (fun j => .inr (.inl j)))
    (fun k => .inr (.inr (.inl k)))) (fun i => .inr (.inr (.inr i)))

def blockMat (y z u : Nat) (r : Formula Empty (x+y+z+u)) :=
  Blocks.extract r (freeNames x y z u)

def tracks (t : InputTree (letters x).elems.length) : Sets x :=
  fun v => (letters x).read (t v)

theorem tracks_onto (X : Sets x) : ∃ t, tracks (x := x) t = X := by
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice (fun v => (letters x).onto (X v))
  exact ⟨t,funext ht⟩

theorem eval_tail (r : Formula Empty (x+y+z+u)) (ok : Blocks.flat r = true)
    (b : Nat) (X : Sets x) :
    sat (tailFormula y z u r) b X ↔ ∀ Y : Sets y, ∃ Z : Sets z, ∀ U : Sets u,
      (blockMat y z u r).eval b (fun v => combine (X v) (Y v) (Z v) (U v)) := by
  simp only [tailFormula,sat,Blocks.some_iff,Blocks.every_iff]
  apply forall_congr'; intro Y
  apply exists_congr; intro Z
  apply forall_congr'; intro U
  rw [blockMat,Blocks.extract_iff _ _ _ _ ok,freeNames,Blocks.append_spec,
    Blocks.append_spec,Blocks.append_spec]
  exact Iff.rfl

variable (p : Matrix (Names x y z u))

def machineS := outer (letters y) (letters z) (xy x y) (xyz x y z) (last p).machine
def toS (b : Nat) := ((last p).machine.infimum (letters z) (xyz x y z)).up b

variable {r : Formula Empty (x+y+z+u)} (ok : Blocks.flat r = true)
include ok

theorem sat_to_S (t : InputTree (letters x).elems.length) (b : Nat)
    (h : sat (tailFormula y z u r) b (tracks t)) :
    ¬ (machineS (blockMat y z u r)).high t (toS (blockMat y z u r) b) := by
  let m := blockMat y z u r
  obtain ⟨_,_,up,_⟩ := ((last m).machine.infimum (letters z) (xyz x y z)).polynomial
  intro hi
  obtain ⟨Y,big⟩ := (supremum_iff ..).mp hi
  obtain ⟨Z,hZ⟩ := (eval_tail r ok b _).mp h Y
  exact up b _ (((last m).machine.infimum_iff ..).mpr ⟨Z,(last m).exact_to_low _ _
    ((truth m t Y Z _).mpr hZ)⟩) big

theorem S_to_sat (t : InputTree (letters x).elems.length) (k : Nat)
    (h : ¬ (machineS (blockMat y z u r)).high t k) :
    sat (tailFormula y z u r) (corrected (blockMat y z u r) k) (tracks t) := by
  let m := blockMat y z u r
  obtain ⟨_,_,_,down⟩ := ((last m).machine.infimum (letters z) (xyz x y z)).polynomial
  apply (eval_tail r ok _ _).mpr
  intro Y
  obtain ⟨Z,hZ⟩ := ((last m).machine.infimum_iff (letters z) (xyz x y z)
    (join (xy x y) t Y) _).mp (down k _ (fun big => h ((supremum_iff ..).mpr ⟨Y,big⟩)))
  exact ⟨Z,(truth m t Y Z _).mp ((last m).low_to_corrected _ _ hZ)⟩

theorem tail_limited {k b : Nat} (cap : threshold (blockMat y z u r) ≤ k)
    (bound : corrected (blockMat y z u r) k ≤ b) :
    Limited (tailFormula y z u r) ↔ LimitedAt (tailFormula y z u r) b := by
  let m := blockMat y z u r
  have up : Uniform (fun t j => sat (tailFormula y z u r) j (tracks t))
      (fun t j => ¬ (machineS m).high t j) := fun j => ⟨_,fun t => sat_to_S ok t j⟩
  have down : Uniform (fun t j => ¬ (machineS m).high t j)
      (fun t j => sat (tailFormula y z u r) j (tracks t)) := fun j => ⟨_,fun t => S_to_sat ok t j⟩
  refine ⟨?_,fun h => ⟨b,h⟩⟩
  rintro ⟨a,yes⟩ X ⟨j,h⟩
  obtain ⟨t,rfl⟩ := tracks_onto X
  have lim := limited_transfer up down ⟨a,fun t => yes (tracks t)⟩
  exact Formula.mono _ bound _ (S_to_sat ok t k (limited_cutoff (machineS m)
    (Nat.le_trans (finiteCap_covers_hull _) cap) lim t ⟨_,sat_to_S ok t j h⟩))

omit ok in
theorem EA_to_B (r : Formula Empty (x+z+u)) (flat : Blocks.flat r = true) :
    let m := blockMat 0 z u r
    let B := (last m).machine.infimum (letters z)
      (fun i Z => xyz x 0 z (xy x 0 i (fun _ => false)) Z)
    let p : Formula Empty x := Blocks.wrap true z (Blocks.wrap false u r)
    (∀ t b, sat p b (tracks t) → B.low t b) ∧
      (∀ t b, B.low t b → sat p ((last m).correction b) (tracks t)) := by
  intro m B f
  let Y : Sets 0 := fun _ _ => false
  constructor
  · intro t b h
    obtain ⟨Z,hZ⟩ := (eval_tail (y := 0) (z := z) (u := u) r flat b _).mp h Y
    exact (BTree.infimum_iff ..).mpr ⟨Z,(last m).exact_to_low _ _ ((truth m t Y Z b).mpr hZ)⟩
  · intro t b h
    obtain ⟨Z,hZ⟩ := (BTree.infimum_iff ..).mp h
    apply (eval_tail (y := 0) (z := z) (u := u) r flat _ _).mpr
    intro W
    have e : W = Y := funext fun _ => funext fun i => Fin.elim0 i
    rw [e]
    exact ⟨Z,(truth m t Y Z _).mp ((last m).low_to_corrected _ _ hZ)⟩

end Cost.Computation
