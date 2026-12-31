import Cost.PilotProgram

/-! Prefix notation. Each symbol records the current number of set
variables. A plain MSO predicate starts with an explicit marker, so
ordinary quantification is distinguishable from the cost prefix. -/
namespace Cost.Computation
open Pilot Index Index.Factor
open Cost.Syntax
variable {k : Nat}

def variableIndex : Var Empty k → Fin k := Sum.elim Empty.elim id
def env (t : Track k) : Addr → Env Empty k := fun u i => t u (variableIndex i)
def atom (op : Op) (n i : Nat) := pair op.tag (pair n i)
def token (op : Op) (n : Nat) := pair op.tag n

def ordinary : {k : Nat} → MSO Empty k → List Nat
  | k,.bot => [atom .bot k 0]
  | k,.root x => [atom .root k (variableIndex x).val]
  | k,.singleton x => [atom .singleton k (variableIndex x).val]
  | k,.subset x y => [atom .subset k (pair (variableIndex x).val (variableIndex y).val)]
  | k,.child x d y => [atom (.child d) k (pair (variableIndex x).val (variableIndex y).val)]
  | k,.neg p => token .neg k :: ordinary p
  | k,.disj p q => token .disj k :: (ordinary p ++ ordinary q)
  | k,.conj p q => token .conj k :: (ordinary p ++ ordinary q)
  | k,.ex p => token .ex k :: ordinary p

def word : {k : Nat} → Formula Empty k → List Nat
  | k,.plain p => token .plain k :: ordinary p
  | k,.size x => [atom .size k (variableIndex x).val]
  | k,.disj p q => token .disj k :: (word p ++ word q)
  | k,.conj p q => token .conj k :: (word p ++ word q)
  | k,.ex p => token .ex k :: word p
  | k,.all p => token .all k :: word p

def code (p : Formula Empty k) := pack (word p)

theorem env_cons (t : Track k) (s : Addr → Bool) : env (cons t s) = Syntax.push (env t) s := by
  funext u i
  cases i with
  | inl v => exact nomatch v
  | inr i => rfl

def mso (p : MSO Empty k) : Pred k := fun t => p.eval (env t)
def sat (p : Formula Empty k) (b : Nat) : Pred k := fun t => p.eval b (env t)

theorem ordinary_run (b : Nat) (p : MSO Empty k) (r : Spec) :
    Run b (ordinary p) r (push (mso p) r) := by
  induction p generalizing r with
  | @bot k => exact ⟨r,rfl,.bot,⟨k,()⟩,r,rfl,rfl,rfl⟩
  | @root k x => exact ⟨r,rfl,.root,⟨k,variableIndex x⟩,r,rfl,rfl,rfl⟩
  | @singleton k x => exact ⟨r,rfl,.singleton,⟨k,variableIndex x⟩,r,rfl,rfl,rfl⟩
  | @subset k x y =>
    exact ⟨r,rfl,.subset,⟨k,variableIndex x,variableIndex y⟩,r,rfl,rfl,rfl⟩
  | @child k x d y =>
    exact ⟨r,rfl,.child d,⟨k,variableIndex x,variableIndex y⟩,r,rfl,rfl,rfl⟩
  | @neg k p ih => exact ⟨_,ih r,.neg,⟨k,mso p⟩,r,rfl,rfl,rfl⟩
  | @conj k p q i j =>
    exact ⟨_,(i _).join (j r),.conj,⟨k,mso p,mso q⟩,r,rfl,rfl,rfl⟩
  | @disj k p q i j =>
    exact ⟨_,(i _).join (j r),.disj,⟨k,mso p,mso q⟩,r,rfl,rfl,rfl⟩
  | @ex k p ih =>
    refine ⟨_,ih r,.ex,⟨k,mso p⟩,r,rfl,rfl,?_⟩
    change push (mso (MSO.ex p)) r = push (fun t => ∃ s, mso p (cons t s)) r
    simp only [mso,env_cons]; rfl

theorem formula_run (b : Nat) (p : Formula Empty k) (r : Spec) :
    Run b (word p) r (push (sat p b) r) := by
  induction p generalizing r with
  | @plain k q => exact ⟨_,ordinary_run b q r,.plain,⟨k,mso q⟩,r,rfl,rfl,rfl⟩
  | @size k x => exact ⟨r,rfl,.size,⟨k,variableIndex x⟩,r,rfl,rfl,rfl⟩
  | @conj k p q i j =>
    exact ⟨_,(i _).join (j r),.conj,⟨k,sat p b,sat q b⟩,r,rfl,rfl,rfl⟩
  | @disj k p q i j =>
    exact ⟨_,(i _).join (j r),.disj,⟨k,sat p b,sat q b⟩,r,rfl,rfl,rfl⟩
  | @ex k p ih =>
    refine ⟨_,ih r,.ex,⟨k,sat p b⟩,r,rfl,rfl,?_⟩
    change push (sat (Formula.ex p) b) r = push (fun t => ∃ s, sat p b (cons t s)) r
    simp only [sat,env_cons]; rfl
  | @all k p ih =>
    refine ⟨_,ih r,.all,⟨k,sat p b⟩,r,rfl,rfl,?_⟩
    change push (sat (Formula.all p) b) r = push (fun t => ∀ s, sat p b (cons t s)) r
    simp only [sat,env_cons]; rfl

theorem formula {X : Type 1} {e : X → Store} {n : Nat} {k b : X → Nat}
    (p : ∀ x, Formula Empty (k x)) (h : Builds e n (fun x => code (p x))) (hb : Builds e n b) :
    Lang e n (fun x => sat (p x) (b x)) :=
  compile (xs := fun x => word (p x)) h hb (fun _ => formula_run ..)

end Cost.Computation
