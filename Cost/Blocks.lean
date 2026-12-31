import Cost.Four
import Cost.Hierarchy

/-! Block order on the very same syntax for the two directions.
The convention is that true is existential. The last bound set in
a block is the zeroth coordinate of its simultaneous assignment. -/
namespace Cost.Syntax.Blocks
open Index Index.Factor
open Four

variable {V W : Type} {n m : Nat}

def lift (f : Var V n → Var W m) : Var V (n+1) → Var W (m+1)
  | .inl v => add (f (.inl v))
  | .inr i => Fin.cases (.inr 0) (fun j => add (f (.inr j))) i
where
  add : Var W m → Var W (m+1)
    | .inl v => .inl v
    | .inr i => .inr i.succ

def change : {n m : Nat} → MSO V n → (Var V n → Var W m) → MSO W m
  | _,_,.bot,_ => .bot
  | _,_,.root x,f => .root (f x)
  | _,_,.singleton x,f => .singleton (f x)
  | _,_,.child x d y,f => .child (f x) d (f y)
  | _,_,.subset x y,f => .subset (f x) (f y)
  | _,_,.neg p,f => .neg (change p f)
  | _,_,.disj p q,f => .disj (change p f) (change q f)
  | _,_,.conj p q,f => .conj (change p f) (change q f)
  | _,_,.ex p,f => .ex (change p (lift f))

theorem lifted (f : Var V n → Var W m) (t : Addr → Env W m) (X : Addr → Bool) :
    (fun u => push t X u ∘ lift f) = push (fun u => t u ∘ f) X := by
  funext u x
  have step (y : Var W m) : push t X u (lift.add y) = t u y := by
    cases y <;> simp [lift.add,push,extend]
  cases x with
  | inl v => exact step _
  | inr i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simpa [Function.comp_def,lift,push,extend] using step (f (.inr i))

theorem change_iff (p : MSO V n) (f : Var V n → Var W m) (t : Addr → Env W m) :
    (change p f).eval t ↔ p.eval (fun u => t u ∘ f) := by
  induction p generalizing m with
  | neg _ ih => exact not_congr (ih f t)
  | disj _ _ i j => exact or_congr (i f t) (j f t)
  | conj _ _ i j => exact and_congr (i f t) (j f t)
  | ex p ih =>
    rw [change,MSO.eval,MSO.eval]
    exact exists_congr fun X => by rw [ih,lifted]
  | _ => exact Iff.rfl

def flat : {n : Nat} → Formula Empty n → Bool
  | _,.plain _ | _,.size _ => true
  | _,.ex _ | _,.all _ => false
  | _,.disj p q | _,.conj p q => flat p && flat q

def extract : {n : Nat} → Formula Empty n → (Var Empty n → V) → Matrix V
  | _,.plain p,f => .plain (change p (fun v => .inl (f v)))
  | _,.size x,f => .size (f x)
  | _,.conj p q,f => .conj (extract p f) (extract q f)
  | _,.disj p q,f => .disj (extract p f) (extract q f)
  | _,.ex _,_ | _,.all _,_ => .plain .bot

theorem extract_iff (p : Formula Empty n) (f : Var Empty n → V) (b : Nat) (t : Addr → V → Bool)
    (ok : flat p = true) : (extract p f).eval b t ↔ p.eval b (fun u => t u ∘ f) := by
  induction p with
  | plain p => exact change_iff p (fun v => .inl (f v)) (Formula.env ∘ t)
  | size _ => exact Iff.rfl
  | conj _ _ i j =>
    have h := Bool.and_eq_true_iff.mp ok
    exact and_congr (i f h.1) (j f h.2)
  | disj _ _ i j =>
    have h := Bool.and_eq_true_iff.mp ok
    exact or_congr (i f h.1) (j f h.2)
  | ex _ | all _ => contradiction

def wrap (e : Bool) : (k : Nat) → Formula Empty (n+k) → Formula Empty n
  | 0,p => p
  | k+1,p => wrap e k (if e then .ex p else .all p)

def add (t : Addr → Env Empty n) : {k : Nat} → Sets k → Addr → Env Empty (n+k)
  | 0,_ => t
  | k+1,X => push (add (k := k) t (fun u i => X u i.succ)) (fun u => X u 0)

def pair (Y : Sets n) (Z : Addr → Bool) : Sets (n+1) := fun u => Fin.cases (Z u) (Y u)

theorem add_pair (t : Addr → Env Empty n) (Y : Sets m) (Z : Addr → Bool) :
    add t (pair Y Z) = push (add t Y) Z := by simp [add,pair]

theorem some_iff (k : Nat) (p : Formula Empty (n+k)) (b : Nat) (t : Addr → Env Empty n) :
    (wrap true k p).eval b t ↔ ∃ X : Sets k, p.eval b (add t X) := by
  induction k with
  | zero => exact ⟨fun h => ⟨fun _ _ => false,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    rw [wrap,ih,ite_eq_left rfl]
    constructor
    · rintro ⟨Y,Z,h⟩
      exact ⟨pair Y Z, by rw [add_pair]; exact h⟩
    · rintro ⟨X,h⟩
      exact ⟨(fun u i => X u i.succ),(fun u => X u 0),h⟩

theorem every_iff (k : Nat) (p : Formula Empty (n+k)) (b : Nat) (t : Addr → Env Empty n) :
    (wrap false k p).eval b t ↔ ∀ X : Sets k, p.eval b (add t X) := by
  induction k with
  | zero => exact ⟨fun h _ => h,fun h => h (fun _ _ => false)⟩
  | succ k ih =>
    rw [wrap,ih,ite_eq_right (by decide : false ≠ true)]
    exact ⟨fun h X => h (fun u i => X u i.succ) (fun u => X u 0),
      fun h Y Z => by simpa only [add_pair] using h (pair Y Z)⟩

end Cost.Syntax.Blocks
