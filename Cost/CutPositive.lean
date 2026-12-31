import Cost.CutFour
import Cost.SizeRegMatrix

namespace Cost.Size
open Index Index.Factor
open Cost.Syntax Cost.Prefix
open Pilot.Finite

def weightF {V : Type} : {n : Nat} → Formula V n → Nat
  | _,.plain p => weight p + 1
  | _,.size _ => 1
  | _,.all p | _,.ex p => weightF p + 1
  | _,.conj p q | _,.disj p q => weightF p + weightF q + 1

private theorem weight_change {V W : Type} {n m : Nat} (p : MSO V n)
    (f : Var V n → Var W m) : weight (Blocks.change p f) = weight p := by
  induction p generalizing m <;> simp [Blocks.change,weight, *]

theorem weightM_extract {V : Type} {n : Nat} (p : Formula Empty n)
    (f : Var Empty n → V) (ok : Blocks.flat p = true) :
    weightM (Blocks.extract p f) = weightF p := by
  induction p with
  | plain p => simp [Blocks.extract,weightM,weightF,weight_change]
  | size _ => rfl
  | ex p | all p => cases ok
  | conj p q ih jh | disj p q ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Blocks.extract,weightM,weightF,ih f a,jh f b]

theorem weight_wrap {n : Nat} (e : Bool) (k : Nat) (p : Formula Empty (n+k)) :
    weightF (Blocks.wrap e k p) = weightF p + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Blocks.wrap,ih]; cases e <;> simp [weightF] <;> omega

private theorem weight_sentence (x y z u : Nat) (p : Formula Empty (0+x+y+z+u)) :
    weightF (Blocks.sentence x y z u p) = weightF p + u + z + y + x := by
  simp only [Blocks.sentence,weight_wrap]

private structure BlocksOf (p : Formula.Closed) where
  x : Nat
  y : Nat
  z : Nat
  u : Nat
  body : Formula Empty (0+x+y+z+u)
  flat : Blocks.flat body = true
  eq : p = Blocks.sentence x y z u body

private theorem decompose (p : Formula.Closed) (order : Blocks.InOrder [true,false,true,false] p) :
    Nonempty (BlocksOf p) := by
  obtain ⟨x,a,eq₁,y,b,eq₂,z,c,eq₃,u,body,eq₄,flat⟩ := order
  exact ⟨⟨x,y,z,u,body,flat,by rw [eq₁,eq₂,eq₃,eq₄]; rfl⟩⟩

private theorem weight_of_blocks {p : Formula.Closed} (a : BlocksOf p) :
    weightF a.body + a.u + a.z + a.y + a.x = weightF p := by
  exact (weight_sentence _ _ _ _ _).symm.trans (congrArg weightF a.eq.symm)

variable {X : Type 1} {e : X → Pilot.Store} {n : Nat}

theorem letters_major {b : X → Nat} (h : Major e n b) :
    Major e n (fun i => (Four.letters (b i)).elems.length) := by
  simp only [Four.letters,Listing.arr_len,Listing.bool_len]
  exact (major (Pilot.constant 2)).pow h

theorem full_letters_major {x y z : X → Nat}
    (a : Major e n (fun i => (Four.letters (x i)).elems.length))
    (b : Major e n (fun i => (Four.letters (y i)).elems.length))
    (c : Major e n (fun i => (Four.letters (z i)).elems.length)) :
    Major e n (fun i => (Four.three (x i) (y i) (z i)).elems.length) := by
  simp only [Four.three,Four.two,Listing.prod_len]
  exact (a.mul b).mul c

variable {x y z u : X → Nat}

theorem four_major (p : ∀ i, Matrix (Four.Names (x i) (y i) (z i) (u i)))
    (hx : Major e n (fun i => (Four.letters (x i)).elems.length))
    (hy : Major e n (fun i => (Four.letters (y i)).elems.length))
    (hz : Major e n (fun i => (Four.letters (z i)).elems.length))
    (q : Major e n (fun i => (Four.last (p i)).machine.states))
    (a : Major e n (fun i => (Four.last (p i)).machine.actions))
    (d : Major e n (fun i => (Four.last (p i)).machine.digits))
    (r : Major e n (fun i => (Four.last (p i)).machine.pairs))
    (corr : ∀ {b : X → Nat}, Major e n b →
      Major e n (fun i => (Four.last (p i)).correction (b i))) :
    ∃ k b, Pilot.Builds e n k ∧ Pilot.Builds e n b ∧
      ∀ i, Four.threshold (p i) ≤ k i ∧ Four.corrected (p i) (k i) ≤ b i := by
  obtain ⟨k,hk,h⟩ := outer_major
    (fun i => Four.letters (y i)) (fun i => Four.letters (z i))
    (fun i => Four.xy (x i) (y i)) (fun i => Four.xyz (x i) (y i) (z i))
    (fun i => (Four.last (p i)).machine) q a d r hz hx hy
  have down := outer_down_major
    (fun i => Four.letters (z i)) (fun i => Four.xyz (x i) (y i) (z i))
    (fun i => (Four.last (p i)).machine) q a d r hz (major hk)
  obtain ⟨b,hb,j⟩ := corr down
  exact ⟨k,b,hk,hb,fun i => ⟨h i,j i⟩⟩

/-- Only the dimensions of the last-block compiler are needed to
turn the finite-value predicate into a fixed-threshold test. -/
theorem positive_using
    (lastSize : ∀ {x y z u : X → Nat}
      (p : ∀ i, Matrix (Four.Names (x i) (y i) (z i) (u i))),
      Major e n (fun i => (Four.three (x i) (y i) (z i)).elems.length) →
      Major e n (fun i => (Four.letters (u i)).elems.length) →
      Major e n (fun i => weightM (p i)) →
      Major e n (fun i => (Four.last (p i)).machine.states) ∧
      Major e n (fun i => (Four.last (p i)).machine.actions) ∧
      Major e n (fun i => (Four.last (p i)).machine.digits) ∧
      Major e n (fun i => (Four.last (p i)).machine.pairs) ∧
      (∀ {b : X → Nat}, Major e n b → Major e n (fun i => (Four.last (p i)).correction (b i))))
    (p : X → Formula.Closed) (order : ∀ i, Blocks.InOrder [true,false,true,false] (p i))
    (bound : Major e n (fun i => weightF (p i))) :
    ∃ k, Pilot.Builds e n k ∧ ∀ i, Embed.Finite (p i) ↔ (p i).eval (k i) Formula.blank := by
  let a (i : X) := Classical.choice (decompose (p i) (order i))
  have h (i : X) := weight_of_blocks (a i)
  have hx := letters_major (bound.mono (g := fun i => (a i).x) (fun i => by have := h i; omega))
  have hy := letters_major (bound.mono (g := fun i => (a i).y) (fun i => by have := h i; omega))
  have hz := letters_major (bound.mono (g := fun i => (a i).z) (fun i => by have := h i; omega))
  have hu := letters_major (bound.mono (g := fun i => (a i).u) (fun i => by have := h i; omega))
  let mat i := Blocks.extract (a i).body (Blocks.naming (a i).x (a i).y (a i).z (a i).u)
  have hm : Major e n (fun i => weightM (mat i)) := by
    refine bound.mono (fun i => ?_)
    rw [show weightM (mat i) = weightF (a i).body from weightM_extract _ _ (a i).flat]
    have := h i
    omega
  obtain ⟨q,m,d,r,c⟩ := lastSize mat (full_letters_major hx hy hz) hu hm
  obtain ⟨k,b,_,hb,ok⟩ := four_major mat hx hy hz q m d r c
  refine ⟨b,hb,fun i => ?_⟩
  rw [(a i).eq]
  exact Blocks.sentence_threshold _ _ _ _ (a i).body (a i).flat (ok i).1 (ok i).2

end Cost.Size
