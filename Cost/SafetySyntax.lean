import Cost.SafetyMatrix

/-! A supplied safety table as an ordinary predicate on the
input bits. Its states are bound inside that predicate. -/
namespace Cost.Computation.Safety
open Index Index.Factor Syntax Generic

variable {k l : Nat} (a : Bits k → Fin l) (D : Projection.DomainCode.Table l)

abbrev vars (k : Nat) := Fin k ⊕ Fin (D.extra+1)

def sends {k : Nat} (q : Fin (D.extra+1)) (j : Fin l) (d : Bool) : FO (vars D k) 1 :=
  .ex (.conj (.child (Fin.succ 0) d 0) (.member 0 (.inr (D.next q j d))))

def checks : FO (vars D k) 0 :=
  FO.all (.conj (exactlyOne (.fin _) (fun q => .member 0 (.inr q)))
    (.conj ((FO.root 0).implies (.member 0 (.inr D.init)))
      (FO.every (List.finRange (D.extra+1)) (fun q =>
        (FO.member 0 (.inr q)).implies (FO.every (List.finRange l) (fun j =>
          (isLetter a 0 Sum.inl j).implies (.conj (truth (D.check q j))
            (.conj (sends D q j false) (sends D q j true)))))))))

def domain : MSO (Fin k) 0 := Bind.close (D.extra+1) (checks a D).compile

def runOK (t : Track k) (s : Track (D.extra+1)) :=
  ∀ u, (∃ i, s u i = true ∧ ∀ j, s u j = true → j = i) ∧
    (u = [] → s u D.init = true) ∧
    ∀ q, s u q = true → D.check q (a (t u)) = true ∧
      s (u ++ [false]) (D.next q (a (t u)) false) = true ∧
      s (u ++ [true]) (D.next q (a (t u)) true) = true

theorem checks_iff (t : Track k) :
    (domain a D).eval (Formula.env ∘ t) ↔ ∃ s, runOK a D t s := by
  rw [domain,Bind.close_iff]
  apply exists_congr
  intro s
  rw [closedFO_iff]
  have one (u r : Addr) : Fin.cases r (fun i => Fin.cases u Fin.elim0 i) (1 : Fin 2) = u := rfl
  simp [checks,FO.eval,FO.eval_all,FO.eval_implies,exactlyOne_iff,isLetter_iff,sends,runOK,one]

theorem domain_iff (t : Track k) :
    (domain a D).eval (Formula.env ∘ t) ↔ D.aut.accepts (fun u => a (t u)) := by
  rw [checks_iff]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨ρ,g⟩ := Classical.axiomOfChoice (fun u => (h u).1)
    refine ⟨ρ,⟨decide_eq_true (((g _).2 _ ((h _).2.1 rfl)).symm),fun u => ?_⟩,fun _ => Reg.zero⟩
    obtain ⟨c,left,right⟩ := (h u).2.2 _ (g u).1
    exact Bool.and_eq_true_iff.mpr ⟨c,decide_eq_true
      ⟨((g _).2 _ left).symm,((g _).2 _ right).symm⟩⟩
  · rintro ⟨ρ,⟨init,step⟩,_⟩
    change Addr → Fin (D.extra+1) at ρ
    refine ⟨fun u (i : Fin (D.extra+1)) => decide (i = ρ u),fun u =>
      ⟨⟨_,decide_eq_true rfl,fun _ => of_decide_eq_true⟩,?_,?_⟩⟩
    · rintro rfl
      exact decide_eq_true (of_decide_eq_true init).symm
    · intro q e
      have eq := of_decide_eq_true e
      subst q
      obtain ⟨ok,h⟩ := Bool.and_eq_true_iff.mp (step u)
      exact ⟨ok,decide_eq_true (of_decide_eq_true h).1.symm,
        decide_eq_true (of_decide_eq_true h).2.symm⟩

end Cost.Computation.Safety
