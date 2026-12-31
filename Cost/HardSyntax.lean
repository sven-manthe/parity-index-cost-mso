import Cost.Embed

namespace Cost.Syntax.Embed
open Index Index.Factor
open Cost.Machine Cost.Machine.Shape.Five

def names : Name → Ref 5
  | .input => .inr 4
  | .choice => .inr 3
  | .query => .inr 2
  | .path => .inr 1
  | .size => .inr 0

def ordinary (f : FO) : MSO Empty 5 :=
  .ex (.conj (.root (zero 5)) (.conj (.singleton (zero 5))
    (translate f (fun a => shift (names a)) (fun _ => zero 5))))

def hard (f : FO) : Formula.Closed :=
  .all (.ex (.all (.ex (.ex (.conj (.plain (ordinary f)) (.size (names .size)))))))

theorem ordinary_iff (f : FO) (t : Addr → Env Empty 5) :
    (ordinary f).eval t ↔ f.eval (fun a u => t u (names a)) (fun _ => []) := by
  have eq (X : Addr → Bool) (single : ∀ v, X v = true ↔ v = []) :=
    translate_iff f (fun a => shift (names a)) (fun _ => zero 5) (push t X)
      (fun _ => []) (fun _ v => single v)
  simp only [ordinary,MSO.eval,push_zero]
  constructor
  · rintro ⟨X,h,⟨u,hu⟩,ok⟩
    have e := (hu []).mp h
    subst u
    simpa only [push_shift] using (eq X hu).mp ok
  · intro ok
    have e (v) : Reg.pin [] v = true ↔ v = [] := Reg.pin_iff
    exact ⟨Reg.pin [],rfl,⟨[],e⟩,(eq _ e).mpr (by simpa only [push_shift])⟩

theorem hard_iff (f : FO) (b : Nat) :
    (hard f).eval b Formula.blank ↔ ∀ T, ∃ X, ∀ U, ∃ P Z,
      f.eval (assign T X U P Z) (fun _ => []) ∧ AtMost (fun u => Z u = true) b := by
  simp only [hard,Formula.eval,ordinary_iff,atMost_iff]
  apply forall_congr'
  intro T
  apply exists_congr
  intro X
  apply forall_congr'
  intro U
  apply exists_congr
  intro P
  apply exists_congr
  intro Z
  let t := push (push (push (push (push Formula.blank T) X) U) P) Z
  have same : (fun a u => t u (names a)) = assign T X U P Z := by
    funext a u
    cases a <;> rfl
  exact and_congr (iff_of_eq (congrArg (fun z => f.eval z (fun _ => [])) same)) Iff.rfl

def family (Φ : Template) (C : Bool → Template) (B : Bool → FO) (n : Nat) :=
  hard (Φ.insert (iterateTemplate C B n))

def Finite (p : Formula.Closed) := ∃ b, p.eval b Formula.blank

theorem same_family (Φ : Template) (C : Bool → Template) (B : Bool → FO) :
    (fun n => Finite (family Φ C B n)) = Family Φ C B := by
  funext n
  exact propext (exists_congr fun b => hard_iff _ b)

/-- Reduction into actual scoped syntax. The only parameter of
the hard subfamily is the template iteration count. -/
theorem syntax_complete :
    ∃ (Φ : Template) (C : Bool → Template) (B : Bool → FO),
      Complete SigmaOne (fun n => Finite (family Φ C B n)) ∧
      ¬ DecidableProblem (fun n => Finite (family Φ C B n)) ∧
      ¬ SigmaOne (fun n => ¬ Finite (family Φ C B n)) := by
  obtain ⟨Φ,C,B,_,_,_,hc,hd,hn⟩ := five_sets
  refine ⟨Φ,C,B,?_⟩
  have e := same_family Φ C B
  refine ⟨e.symm ▸ hc,e.symm ▸ hd,?_⟩
  have neq : (fun n => ¬ Finite (family Φ C B n)) = (fun n => ¬ Family Φ C B n) :=
    funext fun n => congrArg Not (congrFun e n)
  rwa [neq]

end Cost.Syntax.Embed
