import Cost.Syntax

/-! Individual variables as singleton sets, with a syntactic ancestor
test obtained by quantifying over descendant-closed sets. -/
namespace Cost.Generic
open Index Index.Factor
open Cost.Syntax

inductive FO (V : Type) : Nat → Type where
  | bot : FO V n
  | member : Fin n → V → FO V n
  | root : Fin n → FO V n
  | child : Fin n → Bool → Fin n → FO V n
  | ancestor : Fin n → Fin n → FO V n
  | neg : FO V n → FO V n
  | conj : FO V n → FO V n → FO V n
  | disj : FO V n → FO V n → FO V n
  | ex : FO V (n+1) → FO V n

namespace FO
variable {V : Type} {n : Nat}

def eval (sets : Addr → V → Bool) : {n : Nat} → FO V n → (Fin n → Addr) → Prop
  | _,.bot,_ => False
  | _,.member i v,env => sets (env i) v = true
  | _,.root i,env => env i = []
  | _,.child i d j,env => env i ++ [d] = env j
  | _,.ancestor i j,env => env i <+: env j
  | _,.neg p,env => ¬ p.eval sets env
  | _,.conj p q,env => p.eval sets env ∧ q.eval sets env
  | _,.disj p q,env => p.eval sets env ∨ q.eval sets env
  | _,.ex p,env => ∃ a : Addr, p.eval sets (Fin.cases a env)

def implies (p q : FO V n) := p.neg.disj q
def all (p : FO V (n+1)) : FO V n := p.neg.ex.neg
def strict (i j : Fin n) : FO V n := (FO.ancestor i j : FO V n).conj (FO.ancestor j i).neg

@[simp] theorem eval_implies (p q : FO V n) (s : Addr → V → Bool) (ρ : Fin n → Addr) :
    (p.implies q).eval s ρ ↔ (p.eval s ρ → q.eval s ρ) :=
  by simp [implies,eval,Classical.or_iff_not_imp_left]

@[simp] theorem eval_all (p : FO V (n+1)) (s : Addr → V → Bool) (ρ : Fin n → Addr) :
    p.all.eval s ρ ↔ ∀ u : Addr, p.eval s (Fin.cases u ρ) := by
  simp [all,eval]

@[simp] theorem eval_strict (i j : Fin n) (s : Addr → V → Bool) (ρ : Fin n → Addr) :
    (strict (V := V) i j).eval s ρ ↔ ρ i <+: ρ j ∧ (ρ i).length < (ρ j).length := by
  constructor
  · rintro ⟨le,notGe⟩
    exact ⟨le,Nat.lt_of_not_ge (fun ge => notGe (by
      have eq := List.IsPrefix.eq_of_length le (Nat.le_antisymm le.length_le ge)
      change ρ j <+: ρ i
      rw [eq]
      exact List.prefix_refl _))⟩
  · rintro ⟨le,lt⟩
    exact ⟨le,fun h => Nat.not_le_of_lt lt h.length_le⟩

def every {A : Type} (ls : List A) (f : A → FO V n) : FO V n :=
  ls.foldr (fun a p => (f a).conj p) (.neg .bot)

def some {A : Type} (ls : List A) (f : A → FO V n) : FO V n :=
  ls.foldr (fun a p => (f a).disj p) .bot

@[simp] theorem eval_every {A : Type} (ls : List A) (f : A → FO V n)
    (s : Addr → V → Bool) (ρ : Fin n → Addr) :
    (every ls f).eval s ρ ↔ ∀ a ∈ ls, (f a).eval s ρ := by
  induction ls with
  | nil => simp [every,eval]
  | cons a xs ih =>
    change (eval s (f a) ρ ∧ eval s (every xs f) ρ) ↔ _
    simp [ih]

@[simp] theorem eval_some {A : Type} (ls : List A) (f : A → FO V n)
    (s : Addr → V → Bool) (ρ : Fin n → Addr) :
    (some ls f).eval s ρ ↔ ∃ a ∈ ls, (f a).eval s ρ := by
  induction ls with
  | nil => simp [some,eval]
  | cons a xs ih =>
    change (eval s (f a) ρ ∨ eval s (some xs f) ρ) ↔ _
    simp [ih]

private def closedAbove {V : Type} (x y : Fin n) : MSO V n :=
  .neg (.ex (.neg (.disj
    (.neg (.conj (.subset (.inr x.succ) (.inr 0))
      (.conj (.child (.inr 0) false (.inr 0)) (.child (.inr 0) true (.inr 0)))))
    (.subset (.inr y.succ) (.inr 0)))))

private theorem suffix_closed (S : Addr → Bool) (step : ∀ u d, S u = true → S (u++[d]) = true)
    (u : Addr) (hu : S u = true) (w : Addr) : S (u++w) = true := by
  induction w using Labeling.snocInd with
  | nil => simpa
  | snoc w d ih => simpa [List.append_assoc] using step (u++w) d ih

private theorem prefix_iff_closed (a b : Addr) :
    a <+: b ↔ ∀ S : Addr → Bool, S a = true →
      (∀ u, S u = true → S (u++[false]) = true) →
      (∀ u, S u = true → S (u++[true]) = true) → S b = true := by
  constructor
  · rintro ⟨w,rfl⟩ S start left right
    exact suffix_closed S (fun u d => by cases d; exact left u; exact right u) a start w
  · intro test
    let S (v : Addr) := decide (a <+: v)
    have h := test S (decide_eq_true (List.prefix_refl _))
      (fun u h => decide_eq_true ((of_decide_eq_true h : a <+: u).trans (List.prefix_append ..)))
      (fun u h => decide_eq_true ((of_decide_eq_true h : a <+: u).trans (List.prefix_append ..)))
    exact of_decide_eq_true h

def compile : {n : Nat} → FO V n → MSO V n
  | _,.bot => .bot
  | _,.member i v => .subset (.inr i) (.inl v)
  | _,.root i => .root (.inr i)
  | _,.child i d j => .child (.inr i) d (.inr j)
  | _,.ancestor i j => closedAbove i j
  | _,.neg p => .neg p.compile
  | _,.conj p q => .conj p.compile q.compile
  | _,.disj p q => .disj p.compile q.compile
  | _,.ex p => .ex (.conj (.singleton (.inr 0)) p.compile)

def singleEnv (s : Addr → V → Bool) (ρ : Fin n → Addr) : Addr → Env V n :=
  fun u => Sum.elim (s u) (fun i => Reg.pin (ρ i) u)

private theorem subset_pin {S : Addr → Bool} {v : Addr} :
    (∀ u, Reg.pin v u = true → S u = true) ↔ S v = true :=
  ⟨fun h => h v (Reg.pin_iff.mpr rfl),fun h _u eq => (Reg.pin_iff.mp eq).symm ▸ h⟩

theorem compile_iff (p : FO V n) (s : Addr → V → Bool) (ρ : Fin n → Addr) :
    p.compile.eval (singleEnv s ρ) ↔ p.eval s ρ := by
  induction p with
  | bot => rfl
  | member i v => exact subset_pin
  | root i => exact Reg.pin_iff.trans eq_comm
  | child i d j => exact subset_pin.trans Reg.pin_iff
  | ancestor i j =>
    simp only [compile,closedAbove,MSO.eval,eval,not_exists,Classical.not_not,Classical.or_iff_not_imp_left]
    have old (S : Addr → Bool) (u : Addr) (k : Fin _) :
        push (singleEnv s ρ) S u (.inr k.succ) = Reg.pin (ρ k) u := rfl
    have cur (S : Addr → Bool) (u : Addr) :
        push (singleEnv s ρ) S u (.inr 0) = S u := rfl
    simp only [old,cur,subset_pin,and_imp]
    exact (prefix_iff_closed ..).symm
  | neg p ih => exact not_congr (ih ρ)
  | conj p q ih jh => exact and_congr (ih ρ) (jh ρ)
  | disj p q ih jh => exact or_congr (ih ρ) (jh ρ)
  | ex p ih =>
    change (∃ X : Addr → Bool, (∃ a : Addr, ∀ u, X u = true ↔ u = a) ∧
      p.compile.eval (push (singleEnv s ρ) X)) ↔ ∃ a : Addr, p.eval s (Fin.cases a ρ)
    have eq (a : Addr) : push (singleEnv s ρ) (Reg.pin a) = singleEnv s (Fin.cases a ρ) := by
      funext u i
      cases i with
      | inl v => rfl
      | inr i => cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨X,⟨a,h⟩,hp⟩
      have hx : X = Reg.pin a := funext (fun u => Bool.eq_iff_iff.mpr ((h u).trans Reg.pin_iff.symm))
      subst X
      rw [eq] at hp
      exact ⟨a,(ih _).mp hp⟩
    · rintro ⟨a,hp⟩
      refine ⟨Reg.pin a,⟨a,fun _ => Reg.pin_iff⟩,?_⟩
      rw [eq]
      exact (ih _).mpr hp

end FO
end Cost.Generic
