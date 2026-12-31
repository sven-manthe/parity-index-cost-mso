import Cost.GenericTests
import Cost.Blocks

/-! Interpretation of finite observation tests and existential binding
of the state and move tracks inside the ordinary MSO part. -/
namespace Cost.Generic
open Index Index.Factor
open Cost.Syntax

namespace FO
variable {V W : Type}

def substitute (f : ∀ n, Fin n → V → FO W n) : {n : Nat} → FO V n → FO W n
  | _,.bot => .bot
  | n,.member i v => f n i v
  | _,.root i => .root i
  | _,.child i d j => .child i d j
  | _,.ancestor i j => .ancestor i j
  | _,.neg p => .neg (substitute f p)
  | _,.conj p q => .conj (substitute f p) (substitute f q)
  | _,.disj p q => .disj (substitute f p) (substitute f q)
  | _,.ex p => .ex (substitute f p)

theorem substitute_iff (f : ∀ n, Fin n → V → FO W n) (s : Addr → V → Bool)
    (t : Addr → W → Bool)
    (h : ∀ n (ρ : Fin n → Addr) i v, (f n i v).eval t ρ ↔ s (ρ i) v = true)
    {n : Nat} (p : FO V n) (ρ : Fin n → Addr) :
    (substitute f p).eval t ρ ↔ p.eval s ρ := by
  induction p with
  | member i v => exact h _ ρ i v
  | neg p ih => exact not_congr (ih ρ)
  | conj p q ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj p q ih jh => exact or_congr (ih ρ) (jh ρ)
  | ex p ih => exact exists_congr fun u => ih (Fin.cases u ρ)
  | _ => exact Iff.rfl

def rename (f : V → W) {n : Nat} (p : FO V n) : FO W n :=
  p.substitute (fun _ i v => .member i (f v))

theorem rename_iff (f : V → W) {n : Nat} (p : FO V n)
    (t : Addr → W → Bool) (ρ : Fin n → Addr) :
    (p.rename f).eval t ρ ↔ p.eval (fun u v => t u (f v)) ρ :=
  substitute_iff _ _ _ (by intros; exact Iff.rfl) _ _

end FO

namespace Bind
variable {V : Type} {n : Nat}

def wrap : (k : Nat) → MSO V (n+k) → MSO V n
  | 0,p => p
  | k+1,p => wrap k (.ex p)

def add (t : Addr → Env V n) : {k : Nat} → (Addr → Fin k → Bool) → Addr → Env V (n+k)
  | 0,_ => t
  | k+1,X => push (add (k := k) t (fun u i => X u i.succ)) (fun u => X u 0)

theorem wrap_iff (k : Nat) (p : MSO V (n+k)) (t : Addr → Env V n) :
    (wrap k p).eval t ↔ ∃ X : Addr → Fin k → Bool, p.eval (add t X) := by
  induction k with
  | zero => exact ⟨fun h => ⟨fun _ _ => false,h⟩,fun ⟨_,h⟩ => h⟩
  | succ k ih =>
    rw [wrap,ih]
    constructor
    · rintro ⟨Y,Z,h⟩
      exact ⟨fun u => Fin.cases (motive := fun _ => Bool) (Z u) (Y u),h⟩
    · rintro ⟨X,h⟩
      exact ⟨fun u i => X u i.succ,fun u => X u 0,h⟩

def close (k : Nat) (p : MSO (V ⊕ Fin k) 0) : MSO V 0 :=
  wrap k (Blocks.change p (Sum.elim (Sum.elim Sum.inl (fun i => .inr (i.cast (Nat.zero_add k).symm))) Fin.elim0))

private theorem add_zero (t : Addr → V → Bool) {k : Nat} (X : Addr → Fin k → Bool)
    (u : Addr) :
    add (Formula.env ∘ t) X u = Sum.elim (t u) (fun i => X u (i.cast (Nat.zero_add k))) := by
  induction k with
  | zero =>
    funext i
    cases i with
    | inl v => rfl
    | inr i => exact Fin.elim0 i
  | succ k ih =>
    funext i
    cases i with
    | inl v =>
      change add (Formula.env ∘ t) (fun u (i : Fin k) => X u i.succ) u (.inl v) = _
      rw [ih]
      rfl
    | inr i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change add (Formula.env ∘ t) (fun u (i : Fin k) => X u i.succ) u (.inr i) = _
        rw [ih]
        rfl

theorem close_iff (k : Nat) (p : MSO (V ⊕ Fin k) 0) (t : Addr → V → Bool) :
    (close k p).eval (Formula.env ∘ t) ↔
      ∃ X : Addr → Fin k → Bool, p.eval (Formula.env ∘ fun u => Sum.elim (t u) (X u)) := by
  rw [close,wrap_iff]
  apply exists_congr
  intro X
  rw [Blocks.change_iff]
  apply iff_of_eq
  congr 1
  funext u i
  cases i with
  | inl v =>
    rw [add_zero]
    cases v <;> rfl
  | inr j => exact Fin.elim0 j

end Bind
end Cost.Generic
