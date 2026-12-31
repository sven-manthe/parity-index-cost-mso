import Cost.LimitedCode

/-! Testing a fixed threshold inside ordinary MSO. The translation
is only used for its semantics and a bound on the number of tokens. -/
namespace Cost.Computation.Limit
open Syntax Syntax.Embed Size Prefix Index Index.Factor
variable {k : Nat}

/-- A strict descending chain of subsets of length r witnesses
at least r distinct elements. The formula has linear size in r. -/
def chain : (r : Nat) → {k : Nat} → Ref k → MSO Empty k
  | 0,_,_ => .neg .bot
  | r+1,k,x => .ex (.conj (.subset (zero k) (shift x))
      (.conj (.neg (.subset (shift x) (zero k))) (chain r (zero k))))

theorem chain_iff (r : Nat) (x : Ref k) (t : Addr → Env Empty k) :
    (chain r x).eval t ↔ AtLeast r (fun u => t u x = true) := by
  induction r generalizing k with
  | zero =>
    exact ⟨fun _ => ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun _ h => h⟩
  | succ r ih =>
    rw [chain]
    simp only [MSO.eval,push_zero,push_shift,ih]
    constructor
    · rintro ⟨Y,sub,strict,u,inj,mem⟩
      have diff : ∃ v, t v x = true ∧ ¬ Y v = true := by
        apply Classical.byContradiction
        exact fun no => strict (fun v yes => Classical.byContradiction (fun h => no ⟨v,yes,h⟩))
      obtain ⟨v,hv,miss⟩ := diff
      refine ⟨Fin.cases v u,?_,?_⟩
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp
        · intro e; exact False.elim (miss (e.symm ▸ mem _))
        · intro e; exact False.elim (miss (e ▸ mem _))
        · exact inj _ _
      · intro i
        cases i using Fin.cases
        · exact hv
        · exact sub _ (mem _)
    · rintro ⟨u,inj,mem⟩
      refine ⟨fun v => t v x && decide (v ≠ u 0),fun v h => (Bool.and_eq_true_iff.mp h).1,
        fun full => ?_,fun i => u i.succ,fun i j e => Fin.succ_inj.mp (inj _ _ e),?_⟩
      · simpa using full _ (mem 0)
      · intro i
        have h : u i.succ ≠ u 0 := fun e => Fin.succ_ne_zero i (inj _ _ e)
        simp [h,mem]

theorem chain_size (r : Nat) (x : Ref k) : weight (chain r x) = 6*r+2 := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [chain]
    simp only [weight,ih]
    omega

def threshold (b : Nat) : {k : Nat} → Formula Empty k → MSO Empty k
  | _,.plain q => q
  | _,.size x => .neg (chain (b+1) x)
  | _,.conj p q => .conj (threshold b p) (threshold b q)
  | _,.disj p q => .disj (threshold b p) (threshold b q)
  | _,.ex p => .ex (threshold b p)
  | _,.all p => .neg (.ex (.neg (threshold b p)))

theorem threshold_iff (p : Formula Empty k) (b : Nat) (t : Addr → Env Empty k) :
    (threshold b p).eval t ↔ p.eval b t := by
  induction p <;> simp [threshold,Formula.eval,MSO.eval,chain_iff, *]

theorem threshold_size (p : Formula Empty k) (b : Nat) :
    weight (threshold b p) ≤ (6*b+9) * weightF p := by
  induction p <;> simp only [threshold,weight,weightF,chain_size,Nat.mul_add,Nat.mul_one,
    Nat.add_mul] at * <;> omega

end Cost.Computation.Limit
