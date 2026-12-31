import Cost.OpenBlocks
import Cost.LimitedCodeTest

namespace Cost.Computation
open Index Index.Factor Syntax Syntax.Four Pilot Pilot.Finite Size

abbrev universalOrder := [false,true,false]

private structure Tail {x : Nat} (p : Formula Empty x) where
  y : Nat
  z : Nat
  u : Nat
  body : Formula Empty (x+y+z+u)
  flat : Blocks.flat body = true
  eq : p = tailFormula y z u body

private theorem decompose {x : Nat} (p : Formula Empty x) (h : Blocks.InOrder universalOrder p) :
    Nonempty (Tail p) := by
  obtain ⟨y,a,eq₁,z,b,eq₂,u,r,eq₃,flat⟩ := h
  exact ⟨⟨y,z,u,r,flat,by rw [eq₁,eq₂,eq₃]; rfl⟩⟩

private theorem weight_tail {x : Nat} {p : Formula Empty x} (a : Tail p) :
    weightF a.body + a.u + a.z + a.y = weightF p := by
  exact Eq.trans (b := weightF (tailFormula a.y a.z a.u a.body))
    (by simp only [tailFormula,weight_wrap]) (congrArg weightF a.eq.symm)

/-- A bound for the free arity is needed even when some tracks are unused. -/
theorem limited_budget {X : Type 1} {e : X → Store} {n : Nat} {x : X → Nat}
    (p : ∀ i, Formula Empty (x i)) (order : ∀ i, Blocks.InOrder universalOrder (p i))
    (arity : Major e n x) (bound : Major e n (fun i => weightF (p i))) :
    ∃ b, Builds e n b ∧ ∀ i, Limited (p i) ↔ LimitedAt (p i) (b i) := by
  let a i := Classical.choice (decompose (p i) (order i))
  have h (i : X) := weight_tail (a i)
  have hx := letters_major arity
  have hy := letters_major (bound.mono (g := fun i => (a i).y) (fun i => by have := h i; omega))
  have hz := letters_major (bound.mono (g := fun i => (a i).z) (fun i => by have := h i; omega))
  have hu := letters_major (bound.mono (g := fun i => (a i).u) (fun i => by have := h i; omega))
  let mat i := blockMat (a i).y (a i).z (a i).u (a i).body
  have hm : Major e n (fun i => weightM (mat i)) := by
    refine bound.mono (fun i => ?_)
    rw [show weightM (mat i) = weightF (a i).body from weightM_extract _ _ (a i).flat]
    have := h i
    omega
  letI : ∀ i, DecidableEq (Block (a i).u) := fun i => Listing.decFunc (.fin _)
  obtain ⟨q,m,d,r,c⟩ := lastMajor (fun i => letters (a i).u) (fun _ _ => false)
    (fun i => lookup (x i) (a i).y (a i).z (a i).u) mat (full_letters_major hx hy hz) hu hm
  obtain ⟨k,b,_,hb,ok⟩ := four_major mat hx hy hz q m d r c
  refine ⟨b,hb,fun i => ?_⟩
  rw [(a i).eq]
  exact tail_limited (a i).flat (ok i).1 (ok i).2

theorem limited_decision {l : List Bool} (sub : l.Sublist universalOrder) :
    Machine.DecidableProblem (limitedFragment l) := by
  apply decide1
  intro X e n z hz
  apply limitedFragment_test l hz
  intro Y d m j p ord arity input
  have order (i : Y) := Blocks.include_order sub (p i) (ord i)
  obtain ⟨b,hb,h⟩ := limited_budget p order (major arity) (weightF_major p input)
  exact (limitedAt_test p (fun i => Blocks.include_order
    (.cons true (List.Sublist.refl _)) _ (order i)) arity input hb).congr (fun i => (h i).symm)

theorem limited_AEA : Machine.DecidableProblem (limitedFragment universalOrder) :=
  limited_decision (List.Sublist.refl _)

end Cost.Computation
