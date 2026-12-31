import Cost.FixedDecision

namespace Cost.Syntax
open Index Index.Factor
open Cost.Prefix

/-! Positive Boolean matrices and their explicit clause normal form.
Tests use the displayed variables. Ordinary predicates have their
own binders and cannot see the threshold. -/
inductive Matrix (V : Type) where
  | plain (p : MSO V 0)
  | size (v : V)
  | conj (p q : Matrix V)
  | disj (p q : Matrix V)

structure Clause (V : Type) where
  ordinary : MSO V 0
  tests : List V

variable {V : Type}

def Clause.holds (c : Clause V) (b : Nat) (t : Addr → V → Bool) :=
  c.ordinary.eval (Formula.env ∘ t) ∨ ∃ v ∈ c.tests, ¬ AtLeast (b+1) (fun u => t u v = true)

theorem Clause.mono (c : Clause V) {a b} (le : a ≤ b) (t : Addr → V → Bool) :
    c.holds a t → c.holds b t := by
  rintro (yes|⟨v,hv,small⟩)
  · exact .inl yes
  · exact .inr ⟨v,hv,fun h => small (shrink (Nat.succ_le_succ le) h)⟩

def Clause.merge (c d : Clause V) : Clause V :=
  ⟨.disj c.ordinary d.ordinary,c.tests ++ d.tests⟩

theorem Clause.merge_iff (c d : Clause V) (b : Nat) (t : Addr → V → Bool) :
    (c.merge d).holds b t ↔ c.holds b t ∨ d.holds b t := by
  simp only [holds,merge,MSO.eval,List.mem_append]
  constructor
  · rintro ((p|q)|⟨v,h|g,s⟩)
    · exact .inl (.inl p)
    · exact .inr (.inl q)
    · exact .inl (.inr ⟨v,h,s⟩)
    · exact .inr (.inr ⟨v,g,s⟩)
  · rintro ((p|⟨v,h,s⟩)|(q|⟨v,g,s⟩))
    · exact .inl (.inl p)
    · exact .inr ⟨v,.inl h,s⟩
    · exact .inl (.inr q)
    · exact .inr ⟨v,.inr g,s⟩

theorem Clause.failure (c : Clause V) (b : Nat) (t : Addr → V → Bool) :
    ¬ c.holds b t ↔ ¬ c.ordinary.eval (Formula.env ∘ t) ∧
      ∀ i : Fin c.tests.length, AtLeast (b+1) (fun u => t u (c.tests.get i) = true) := by
  constructor
  · intro no
    exact ⟨fun h => no (.inl h),fun i => Classical.byContradiction fun h =>
      no (.inr ⟨_,List.get_mem _ i,h⟩)⟩
  · rintro ⟨n,h⟩ (yes|⟨v,hv,small⟩)
    · exact n yes
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    exact small (h i)

namespace Matrix

def eval (b : Nat) (t : Addr → V → Bool) : Matrix V → Prop
  | .plain p => p.eval (Formula.env ∘ t)
  | .size v => ¬ AtLeast (b+1) (fun u => t u v = true)
  | .conj p q => eval b t p ∧ eval b t q
  | .disj p q => eval b t p ∨ eval b t q

def cnf : Matrix V → List (Clause V)
  | .plain p => [⟨p,[]⟩]
  | .size v => [⟨.bot,[v]⟩]
  | .conj p q => p.cnf ++ q.cnf
  | .disj p q => p.cnf.flatMap (fun x => q.cnf.map x.merge)

theorem cnf_iff (p : Matrix V) (b : Nat) (t : Addr → V → Bool) :
    (∀ c ∈ p.cnf, c.holds b t) ↔ p.eval b t := by
  induction p with
  | plain p => simp [cnf,eval,Clause.holds]
  | size v => simp [cnf,eval,Clause.holds,MSO.eval]
  | conj p q ih jh => simp [cnf,eval,or_imp,forall_and,ih,jh]
  | disj p q ih jh =>
    rw [eval,← ih,← jh]
    simp only [cnf,List.mem_flatMap,List.mem_map]
    constructor
    · intro h
      by_cases good : ∀ c ∈ p.cnf, c.holds b t
      · exact .inl good
      right
      intro d hd
      apply Classical.byContradiction
      intro bad
      exact good fun c hc => ((c.merge_iff d b t).mp (h _ ⟨c,hc,d,hd,rfl⟩)).resolve_right bad
    · rintro h _ ⟨c,hc,d,hd,rfl⟩
      exact (c.merge_iff d b t).mpr (h.imp (fun g => g c hc) (fun g => g d hd))

end Matrix
end Cost.Syntax
