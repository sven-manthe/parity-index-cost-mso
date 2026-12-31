import Cost.SepParity

/-! Ordinary MSO test of the regular input language in Section 2.
Quantifying the state sets once fixes one run for the whole tree.
In particular, both children must belong to a single transition. -/

namespace Cost.Sep
open Index Index.Factor Cost.Syntax Cost.Generic

section

variable {V A : Type} [DecidableEq A] (ls : Listing A) (key : A → V)

def guardF : FO V 0 := FO.all (exactlyOne ls fun a => .member 0 (key a))

theorem guardF_iff (s : Addr → V → Bool) :
    (guardF ls key).eval s Fin.elim0 ↔
      ∃ ρ : Addr → A, ∀ u a, s u (key a) = true ↔ ρ u = a := by
  simp only [guardF,FO.eval_all,exactlyOne_iff,FO.eval,Fin.cases_zero]
  constructor
  · intro h
    obtain ⟨ρ,p⟩ := Classical.axiomOfChoice h
    exact ⟨ρ,fun u a => ⟨fun y => ((p u).2 a y).symm,fun eq => eq ▸ (p u).1⟩⟩
  · rintro ⟨ρ,p⟩ u
    exact ⟨ρ u,(p u _).mpr rfl,fun j y => ((p u j).mp y).symm⟩

end

variable {V : Type} {l : Nat} (X : Aut l) (test : ∀ {n}, Fin n → Fin l → FO V n)

private def inState {n : Nat} (i : Fin n) (q : X.Q) : FO (V ⊕ X.Q) n :=
  .member i (.inr q)

private def childState (d : Bool) (q : X.Q) : FO (V ⊕ X.Q) 1 :=
  .ex (.conj (.child (Fin.succ 0) d 0) (inState X 0 q))

private def transition : FO (V ⊕ X.Q) 1 :=
  FO.some (List.finRange l) fun a => .conj ((test 0 a).rename .inl) (
    FO.some (List.finRange X.states) fun q => .conj (inState X 0 q) (
      FO.some (List.finRange X.states) fun r => .conj (childState X false r) (
        FO.some (List.finRange X.states) fun z => .conj (childState X true z)
          (truth (X.delta a q r z)))))

private def legalRun : FO (V ⊕ X.Q) 0 :=
  .conj (.ex (.conj (.root 0) (FO.some (List.finRange X.states)
    (fun q => .conj (inState X 0 q) (truth (X.initial q))))))
    (FO.all (transition X test))

private def uniqueState : FO (V ⊕ X.Q) 0 :=
  guardF (.fin X.states) Sum.inr

/-- The state tracks are bound inside the ordinary MSO test. -/
def accepts : MSO V 0 :=
  Bind.close X.states (.conj (uniqueState X).compile
    (.conj (legalRun X test).compile (parity (.fin _) X.priority (inState X))))

variable (s : Addr → V → Bool) (t : InputTree l)
  (good : ∀ n (r : Fin n → Addr) i x, (test i x).eval s r ↔ t (r i) = x)

private theorem uniqueState_iff (Y : Addr → X.Q → Bool) :
    (uniqueState X).eval (fun u => Sum.elim (s u) (Y u)) Fin.elim0 ↔
      ∃ ρ : X.Assignment, ∀ u q, Y u q = true ↔ ρ u = q :=
  guardF_iff (.fin X.states) Sum.inr (fun u => Sum.elim (s u) (Y u))

include good in
private theorem legalRun_iff (Y : Addr → X.Q → Bool) (ρ : X.Assignment)
    (h : ∀ u q, Y u q = true ↔ ρ u = q) :
    (legalRun X test).eval (fun u => Sum.elim (s u) (Y u)) Fin.elim0 ↔ X.Legal t ρ := by
  simp only [legalRun,transition,childState,inState,FO.eval_all,FO.eval_some,FO.eval,
    FO.rename_iff,Fin.cases_zero,Fin.cases_succ,Sum.elim_inl,Sum.elim_inr,truth_iff,
    List.mem_finRange,true_and,good,h,exists_eq_left,exists_eq_left',Aut.Legal]

include good in
theorem accepts_iff :
    (accepts X test).eval (Formula.env ∘ s) ↔ X.accepts t := by
  rw [accepts,Bind.close_iff]
  simp only [MSO.eval,closedFO_iff,uniqueState_iff]
  have ok (Y : Addr → X.Q → Bool) (ρ : X.Assignment)
      (h : ∀ u q, Y u q = true ↔ ρ u = q) :=
    and_congr (legalRun_iff X test s t good Y ρ h)
      (parity_iff (.fin _) X.priority (inState X) (fun u => Sum.elim (s u) (Y u)) ρ
        (fun _ r i q => h (r i) q))
  constructor
  · rintro ⟨Y,⟨ρ,h⟩,run⟩
    exact ⟨ρ,(ok Y ρ h).mp run⟩
  · rintro ⟨ρ,run⟩
    let Y (u : Addr) (q : X.Q) := decide (ρ u = q)
    have h (u q) : Y u q = true ↔ ρ u = q := decide_eq_true_iff
    exact ⟨Y,⟨ρ,h⟩,(ok Y ρ h).mpr run⟩

end Cost.Sep
