import Cost.PrefixRegular

namespace Cost.Reg
open Index Index.Factor
variable {l : Nat} (A B : Aut l)

def sum : Listing (A.Q ⊕ B.Q) :=
  ⟨(List.finRange A.states).map Sum.inl ++ (List.finRange B.states).map Sum.inr,by
    rintro (a|b) <;> simp⟩

def good : A.Q ⊕ B.Q → Bool
  | .inl q => A.initial q
  | .inr q => B.initial q

def pr : A.Q ⊕ B.Q → Nat
  | .inl q => A.priority q
  | .inr q => B.priority q

def rule (x : Fin l) : A.Q ⊕ B.Q → A.Q ⊕ B.Q → A.Q ⊕ B.Q → Bool
  | .inl q,.inl a,.inl b => A.delta x q a b
  | .inr q,.inr a,.inr b => B.delta x q a b
  | _,_,_ => false

def union : Aut l where
  states := (sum A B).elems.length
  initial q := good A B ((sum A B).read q)
  priority q := pr A B ((sum A B).read q)
  delta x q a b := rule A B x ((sum A B).read q) ((sum A B).read a) ((sum A B).read b)

theorem union_iff (t : InputTree l) :
    (union A B).accepts t ↔ A.accepts t ∨ B.accepts t := by
  constructor
  · rintro ⟨ρ,⟨init,step⟩,fair⟩
    let r (u : Addr) := (sum A B).read (ρ u)
    change good A B (r []) = true at init
    change ∀ u, rule A B (t u) (r u) (r (u++[false])) (r (u++[true])) = true at step
    change ∀ δ : Word.Ray, MaxEven (fun i => pr A B (r (Odd.pref δ i))) at fair
    cases start : r [] with
    | inl a =>
      left
      have ex (u) : ∃ q, r u = .inl q := by
        induction u using Labeling.snocInd with
        | nil => exact ⟨a,start⟩
        | snoc u d ih =>
          obtain ⟨q,h⟩ := ih
          have ok := step u
          rw [h] at ok
          cases x : r (u++[false]) <;> cases y : r (u++[true]) <;>
            cases d <;> simp [x,y,rule] at ok ⊢
      obtain ⟨q,h⟩ := Classical.axiomOfChoice ex
      simp only [h,good,rule,pr] at init step fair
      exact ⟨q,⟨init,step⟩,fair⟩
    | inr b =>
      right
      have ex (u) : ∃ q, r u = .inr q := by
        induction u using Labeling.snocInd with
        | nil => exact ⟨b,start⟩
        | snoc u d ih =>
          obtain ⟨q,h⟩ := ih
          have ok := step u
          rw [h] at ok
          cases x : r (u++[false]) <;> cases y : r (u++[true]) <;>
            cases d <;> simp [x,y,rule] at ok ⊢
      obtain ⟨q,h⟩ := Classical.axiomOfChoice ex
      simp only [h,good,rule,pr] at init step fair
      exact ⟨q,⟨init,step⟩,fair⟩
  · rintro (⟨q,⟨init,step⟩,fair⟩|⟨q,⟨init,step⟩,fair⟩)
    · refine ⟨fun u => (sum A B).code (.inl (q u)),⟨?_,?_⟩,?_⟩ <;>
        simp only [union,Listing.read_code,good,rule,pr] <;> assumption
    · refine ⟨fun u => (sum A B).code (.inr (q u)),⟨?_,?_⟩,?_⟩ <;>
        simp only [union,Listing.read_code,good,rule,pr] <;> assumption

end Cost.Reg
