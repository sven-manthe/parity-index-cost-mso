import Cost.MachineTwoNames
import Cost.FixedDecision

/-! Relate the five-set first-order templates to the common cost
syntax. A first-order binder introduces a singleton in the ordinary
predicate, never in the prefix that can access the bound. -/
namespace Cost.Syntax
open Index Index.Factor
open Cost.Prefix
open Cost.Machine.Shape.Five

theorem atMost_iff (p : Addr → Prop) (b : Nat) : AtMost p b ↔ ¬ AtLeast (b+1) p := by
  constructor
  · rintro ⟨xs,len,all⟩ ⟨u,i,g⟩
    have nd : (List.ofFn u).Nodup := by
      apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro j k hj hk eq
      rw [List.getElem_ofFn,List.getElem_ofFn] at eq
      exact congrArg Fin.val (i _ _ eq)
    have sub : List.ofFn u ⊆ xs := by
      intro v hv
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
      exact all _ (g j)
    have h := nd.length_le_of_subset sub
    rw [List.length_ofFn] at h
    omega
  · intro no
    induction b with
    | zero =>
      refine ⟨[],Nat.le_refl _,fun u h => False.elim (no ⟨fun _ => u,?_,fun _ => h⟩)⟩
      intro i j _; omega
    | succ b ih =>
      by_cases existsSmall : AtLeast (b+1) p
      · obtain ⟨u,i,g⟩ := existsSmall
        refine ⟨List.ofFn u,by simp,?_⟩
        intro v hv
        apply Classical.byContradiction
        intro miss
        let w : Fin (b+2) → Addr := Fin.cases v u
        apply no
        refine ⟨w,?_,?_⟩
        · intro a c
          cases a using Fin.cases <;> cases c using Fin.cases <;> simp [w]
          · intro eq
            exact False.elim (miss (List.mem_ofFn.mpr ⟨_,eq.symm⟩))
          · intro eq
            exact False.elim (miss (List.mem_ofFn.mpr ⟨_,eq⟩))
          · exact i _ _
        · intro a
          cases a using Fin.cases
          · exact hv
          · exact g _
      · obtain ⟨xs,len,h⟩ := ih existsSmall
        exact ⟨xs,Nat.le.step len,h⟩

namespace Embed
variable {n : Nat}
abbrev Ref (n : Nat) := Var Empty n
def shift : Ref n → Ref (n+1)
  | .inl v => nomatch v
  | .inr i => .inr i.succ

def zero (n : Nat) : Ref (n+1) := .inr 0

def translate : (f : FO) → {n : Nat} → (Name → Ref n) → (Bool → Ref n) → MSO Empty n
  | .member a x,_,s,q => .subset (q x) (s a)
  | .successor d x y,_,_,q => .child (q x) d (q y)
  | .neg a,_,s,q => .neg (translate a s q)
  | .conj a b,_,s,q => .conj (translate a s q) (translate b s q)
  | .ex x a,n,s,q => .ex (.conj (.singleton (zero n))
      (translate a (fun r => shift (s r)) (fun y => if y = x then zero n else shift (q y))))

@[simp] theorem push_shift (t : Addr → Env Empty n) (X : Addr → Bool) (u : Addr) (v : Ref n) :
    push t X u (shift v) = t u v := by
  cases v with
  | inl v => exact nomatch v
  | inr i => simp [push,shift,extend]

@[simp] theorem push_zero (t : Addr → Env Empty n) (X : Addr → Bool) (u : Addr) :
    push t X u (zero n) = X u := rfl

theorem translate_iff (f : FO) (s : Name → Ref n) (q : Bool → Ref n) (t : Addr → Env Empty n)
    (ρ : Bool → Addr) (h : ∀ x u, t u (q x) = true ↔ u = ρ x) :
    (translate f s q).eval t ↔ f.eval (fun a u => t u (s a)) ρ := by
  induction f generalizing n ρ with
  | member a x => simp [translate,MSO.eval,FO.eval,h]
  | successor d x y => simp [translate,MSO.eval,FO.eval,h,eq_comm]
  | neg f ih => simp only [translate,MSO.eval,FO.eval,ih s q t ρ h]
  | conj f g ih jh => simp only [translate,MSO.eval,FO.eval,ih s q t ρ h,jh s q t ρ h]
  | ex x f ih =>
    simp only [translate,MSO.eval,FO.eval,push_zero]
    have eq (X : Addr → Bool) (u : Addr) (single : ∀ v, X v = true ↔ v = u) :=
      ih (fun a => shift (s a)) (fun y => if y = x then zero n else shift (q y))
        (push t X) (fun y => if y = x then u else ρ y)
        (fun y v => by by_cases e : y = x <;> simp [e,single,h])
    constructor
    · rintro ⟨X,⟨u,hx⟩,ok⟩
      exact ⟨u,by simpa only [push_shift] using (eq X u hx).mp ok⟩
    · rintro ⟨u,ok⟩
      have e (v) : Reg.pin u v = true ↔ v = u := Reg.pin_iff
      exact ⟨Reg.pin u,⟨u,e⟩,(eq _ u e).mpr (by simpa only [push_shift])⟩

end Embed
end Cost.Syntax
