import Cost.SizeRegSyntax
import Cost.Matrix

namespace Cost.Size
open Cost.Syntax

def weightM {V : Type} : Matrix V → Nat
  | .plain p => weight p + 1
  | .size _ => 1
  | .conj p q | .disj p q => weightM p + weightM q + 1

theorem clause_size {V : Type} (p : Matrix V) (c : Clause V) (h : c ∈ p.cnf) :
    weight c.ordinary ≤ weightM p ∧ c.tests.length ≤ weightM p := by
  induction p generalizing c with
  | plain p =>
    obtain rfl : c = ⟨p,[]⟩ := by simpa [Matrix.cnf] using h
    simp [weightM]
  | size i =>
    obtain rfl : c = ⟨.bot,[i]⟩ := by simpa [Matrix.cnf] using h
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | conj p q ih jh =>
    rcases List.mem_append.mp h with hp|hq <;> simp only [weightM]
    · have a := ih c hp
      omega
    · have b := jh c hq
      omega
  | disj p q ih jh =>
    change c ∈ p.cnf.flatMap (fun x => q.cnf.map x.merge) at h
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    have sa := ih a ha
    have sb := jh b hb
    simp [Clause.merge,weight,weightM]
    omega

private theorem product_length {A B C : Type} (a : List A) (b : List B) (f : A → B → C) :
    (a.flatMap (fun x => b.map (f x))).length = a.length*b.length := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem cnf_length {V : Type} (p : Matrix V) :
    p.cnf.length ≤ 2^weightM p := by
  induction p with
  | plain p =>
    simp [Matrix.cnf,weightM]
    exact Nat.one_le_pow _ _ (by decide)
  | size i => exact Nat.le_succ 1
  | conj p q ih jh =>
    simp only [Matrix.cnf,List.length_append,weightM]
    have a := Nat.le_trans ih (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_right (weightM p) (weightM q)))
    have b := Nat.le_trans jh (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_add_left (weightM q) (weightM p)))
    simpa [Nat.pow_succ,Nat.mul_two] using Nat.add_le_add a b
  | disj p q ih jh =>
    simp only [Matrix.cnf,weightM,product_length]
    exact Nat.le_trans (Nat.mul_le_mul ih jh) (by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

end Cost.Size
