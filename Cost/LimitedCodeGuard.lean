import Cost.LimitedCodeMSO

/-! Move an ordinary MSO guard underneath all the cost quantifiers,
then existentially bind the free input sets. -/
namespace Cost.Computation.Limit
open Syntax Syntax.Blocks Size Index Index.Factor
variable {k : Nat}

def weaken (q : MSO Empty k) : MSO Empty (k+1) := change q Embed.shift

theorem weaken_iff (q : MSO Empty k) (t : Addr → Env Empty k) (X : Addr → Bool) :
    (weaken q).eval (Syntax.push t X) ↔ q.eval t := by
  rw [weaken,change_iff]
  have e : (fun u => Syntax.push t X u ∘ Embed.shift) = t := by
    funext u x
    exact Embed.push_shift ..
  rw [e]

private theorem change_size {j : Nat} (q : MSO Empty k) (f : Var Empty k → Var Empty j) :
    weight (change q f) = weight q := by
  induction q generalizing j <;> simp [change,weight, *]

def restrict : {k : Nat} → Formula Empty k → MSO Empty k → Formula Empty k
  | _,.ex p,q => .ex (restrict p (weaken q))
  | _,.all p,q => .all (restrict p (weaken q))
  | _,p,q => .conj (.plain q) p

theorem restrict_size (p : Formula Empty k) (q : MSO Empty k) :
    weightF (restrict p q) = weight q + 2 + weightF p := by
  induction p <;> simp only [restrict,weightF, *,weaken,change_size] <;> omega

theorem restrict_iff (p : Formula Empty k) (q : MSO Empty k) (c : Nat)
    (t : Addr → Env Empty k) :
    (restrict p q).eval c t ↔ q.eval t ∧ p.eval c t := by
  induction p with
  | ex p ih =>
    simp only [restrict,Formula.eval,ih,weaken_iff]
    exact ⟨fun ⟨x,g,h⟩ => ⟨g,x,h⟩,fun ⟨g,x,h⟩ => ⟨x,g,h⟩⟩
  | all p ih =>
    simp only [restrict,Formula.eval,ih,weaken_iff]
    exact ⟨fun h => ⟨(h (fun _ => false)).1,fun x => (h x).2⟩,fun ⟨g,h⟩ x => ⟨g,h x⟩⟩
  | _ => exact Iff.rfl

def weakenBy (q : MSO Empty k) : (j : Nat) → MSO Empty (k+j)
  | 0 => q
  | j+1 => weaken (weakenBy q j)

theorem restrict_wrap (q : MSO Empty k) (e : Bool) (j : Nat) (p : Formula Empty (k+j)) :
    restrict (wrap e j p) q = wrap e j (restrict p (weakenBy q j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wrap,ih,wrap]
    cases e <;> rfl

theorem restrict_order (p : Formula Empty k) (q : MSO Empty k) (l : List Bool)
    (h : InOrder l p) : InOrder l (restrict p q) := by
  induction l generalizing k with
  | nil =>
    cases p <;> simp [InOrder,restrict,flat] at h ⊢ <;> assumption
  | cons e l ih =>
    obtain ⟨j,r,rfl,g⟩ := h
    rw [restrict_wrap]
    exact ⟨j,_,rfl,ih r _ g⟩

private theorem ex_wrap (j : Nat) (p : Formula Empty (k+1+j)) :
    Formula.ex (wrap (n := k+1) true j p) =
      wrap (n := k) true (j+1) (cast (congrArg (Formula Empty) (Nat.succ_add k j)) p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [wrap,ih]
    conv => rhs; rw [wrap]
    congr 1
    have move {a b : Nat} (h : a = b) (r : Formula Empty (a+1)) :
        cast (congrArg (Formula Empty) h) r.ex =
          (cast (congrArg (Formula Empty) (congrArg Nat.succ h)) r).ex := by
      cases h; rfl
    exact move (Nat.succ_add k j) p

theorem ex_order (p : Formula Empty (k+1)) {l : List Bool} (h : InOrder (true::l) p) :
    InOrder (true::l) p.ex := by
  obtain ⟨j,r,rfl,g⟩ := h
  refine ⟨j+1,_,ex_wrap j r,?_⟩
  have move {a b : Nat} (h : a = b) (q : Formula Empty a) (ok : InOrder l q) :
      InOrder l (cast (congrArg (Formula Empty) h) q) := by
    cases h; exact ok
  exact move (Nat.succ_add k j) r g

def close : {k : Nat} → Formula Empty k → Formula.Closed
  | 0,p => p
  | _+1,p => close p.ex

theorem close_order (p : Formula Empty k) (h : InOrder positiveOrder p) :
    InOrder positiveOrder (close p) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih p.ex (ex_order p h)

theorem close_size (p : Formula Empty k) : weightF (close p) = weightF p + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [close,ih,weightF]; omega

theorem close_iff (p : Formula Empty k) (b : Nat) :
    (close p).eval b Formula.blank ↔ ∃ t, sat p b t := by
  induction k with
  | zero =>
    have e (t : Track 0) : env t = Formula.blank := by
      funext u i; exact Fin.elim0 (variableIndex i)
    simp only [sat,e,close]
    exact ⟨fun h => ⟨fun _ _ => false,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    rw [close,ih]
    simp only [sat,Formula.eval]
    constructor
    · rintro ⟨t,X,h⟩
      exact ⟨cons t X,by rw [env_cons]; exact h⟩
    · rintro ⟨t,h⟩
      let u : Track k := fun a i => t a i.succ
      let X := fun a => t a 0
      have e : cons u X = t := by
        funext a i
        cases i using Fin.cases <;> rfl
      refine ⟨u,X,?_⟩
      rw [← env_cons,e]
      exact h

def witness (p : Formula Empty k) (b : Nat) : Formula.Closed :=
  close (restrict p (.neg (threshold b p)))

theorem witness_order (p : Formula Empty k) (b : Nat) (h : InOrder positiveOrder p) :
    InOrder positiveOrder (witness p b) :=
  close_order _ (restrict_order p _ _ h)

theorem witness_size (p : Formula Empty k) (b : Nat) :
    weightF (witness p b) ≤ (6*b+9) * weightF p + 3 + weightF p + k := by
  rw [witness,close_size,restrict_size,weight]
  have := threshold_size p b
  omega

theorem witness_iff (p : Formula Empty k) (b c : Nat) :
    (witness p b).eval c Formula.blank ↔ ∃ t, ¬ sat p b t ∧ sat p c t := by
  simp only [witness,close_iff,sat,restrict_iff,MSO.eval,threshold_iff]

end Cost.Computation.Limit
