import Cost.SepSpec
import Cost.GenericCompiledPath

/-! Ordinary MSO in Section 2. Guess both maxima once. Test them
independently on each half-open interval up to the next start or y. -/
namespace Cost.Sep
open Index Index.Factor Cost.Syntax Cost.Generic

variable {V A : Type} {n : Nat} (ls : Listing A)
  (test : ∀ {n}, Fin n → A → FO V n)

def checkAt (i : Fin n) (p : A → Bool) : FO V n :=
  FO.some ls.elems fun a => (test i a).conj (truth (p a))

theorem checkAt_iff (s : Addr → V → Bool) (ρ : Addr → A)
    (good : ∀ n (r : Fin n → Addr) i x, (test i x).eval s r ↔ ρ (r i) = x)
    (i : Fin n) (p : A → Bool) (r : Fin n → Addr) :
    (checkAt ls test i p).eval s r ↔ p (ρ (r i)) = true := by
  simp [checkAt,FO.eval,ls.covers,good]

variable (mark : V)

def segmentF (u v : Fin n) : FO V n :=
  (FO.ancestor u v).conj (FO.all ((FO.member 0 mark).implies
    ((FO.strict u.succ 0).implies (FO.ancestor 0 v.succ).neg)))

theorem segmentF_iff (u v : Fin n) (s : Addr → V → Bool) (r : Fin n → Addr) :
    (segmentF mark u v).eval s r ↔ segment (fun x => s x mark) (r u) (r v) := by
  simp only [segmentF,segment,FO.eval,FO.eval_all,FO.eval_implies,FO.eval_strict,
    Fin.cases_zero,Fin.cases_succ]

def peakF (y u : Fin n) (f : A → Nat) (p : Nat) : FO V n :=
  FO.conj
    (.ex ((FO.strict 0 y.succ).conj ((segmentF mark u.succ 0).conj
      (checkAt ls test 0 (fun a => decide (f a = p))))))
    (FO.all ((FO.strict 0 y.succ).implies ((segmentF mark u.succ 0).implies
      (checkAt ls test 0 (fun a => decide (f a ≤ p))))))

theorem peakF_iff (s : Addr → V → Bool) (ρ : Addr → A)
    (good : ∀ n (r : Fin n → Addr) i x, (test i x).eval s r ↔ ρ (r i) = x)
    (y u : Fin n) (f : A → Nat) (p : Nat) (r : Fin n → Addr) :
    (peakF ls test mark y u f p).eval s r ↔
      Peak (fun x => s x mark) (r y) (r u) (f ∘ ρ) p := by
  simp only [peakF,Peak,FO.eval,FO.eval_all,FO.eval_implies,FO.eval_strict,
    segmentF_iff,checkAt_iff ls test s ρ good,decide_eq_true_eq,Function.comp_apply]
  simp only [Fin.cases_zero,Fin.cases_succ]

def badF (f g : A → Nat) : FO V 0 :=
  FO.ex (FO.some ls.elems fun a => FO.some ls.elems fun b =>
    (truth (decide (f a % 2 = 1))).conj ((truth (decide (g b % 2 = 0))).conj
      ((FO.ex (.member 0 mark)).conj (FO.all ((FO.member 0 mark).implies
        ((FO.strict 0 (Fin.succ 0)).conj
          ((peakF ls test mark (Fin.succ 0) 0 f (f a)).conj
           (peakF ls test mark (Fin.succ 0) 0 g (g b)))))))))

theorem badF_iff (s : Addr → V → Bool) (ρ : Addr → A)
    (good : ∀ n (r : Fin n → Addr) i x, (test i x).eval s r ↔ ρ (r i) = x)
    (f g : A → Nat) :
    (badF ls test mark f g).eval s Fin.elim0 ↔
      Bad (fun x => s x mark) (f ∘ ρ) (g ∘ ρ) := by
  simp only [badF,FO.eval,FO.eval_some,ls.covers,true_and,truth_iff,decide_eq_true_eq,
    FO.eval_all,FO.eval_implies,FO.eval_strict,peakF_iff ls test mark s ρ good,
    Fin.cases_zero,Fin.cases_succ]
  constructor
  · rintro ⟨y,a,b,h⟩
    exact ⟨y,f a,g b,h⟩
  · rintro ⟨y,p,e,hp,he,hU,h⟩
    obtain ⟨u,hu⟩ := hU
    obtain ⟨_,⟨⟨v,_,_,hv⟩,_⟩,⟨⟨w,_,_,hw⟩,_⟩⟩ := h u hu
    subst p e
    exact ⟨y,ρ v,ρ w,hp,he,⟨u,hu⟩,h⟩

end Cost.Sep
