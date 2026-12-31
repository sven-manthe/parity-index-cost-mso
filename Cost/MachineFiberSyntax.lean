import Cost.MachineFiberContext

namespace Cost.Machine.Shape.Five.External
open Row Row.Binary

variable {α S : Type} (ls : Index.Listing α) (M : System α S)

noncomputable def input (V : Env) := (raw ls).decode (V .input)

theorem symbol (r : Symbol α → Prop) :
    Definable fun V u => r (input ls V u) :=
  ((raw ls).observed .input).test (raw ls).symbols r

theorem unary_test :
    ∃ (K : Context) (B : Unary), ∀ n V u,
      (K.iter B n).eval V u ↔
        UnaryFormula.eval M (input ls V) (UnaryFormula.test n) u := by
  obtain ⟨finish,fin⟩ := symbol ls (r := fun s => s = .finish)
  obtain ⟨cell,pos⟩ := symbol ls (r := fun s => ∃ b f a, s = .cell b f a)
  obtain ⟨one,read⟩ := symbol ls (r := fun s =>
    ∃ b f a, s = .cell b f a ∧ M.first a.2.1 = true)
  refine ⟨step finish cell one,base finish cell one,?_⟩
  intro n
  induction n with
  | zero =>
    intro V u
    simp only [Context.iter,base,Unary.disj_eval,Unary.eval,fin,pos,read,
      UnaryFormula.test,UnaryFormula.base,UnaryFormula.eval,IsCell]
  | succ n ih =>
    intro V u
    simp only [Context.iter,step,Context.disj_eval,Context.fill,Unary.eval,fin,pos,read,
      UnaryFormula.test,UnaryFormula.context,UnaryFormula.eval,IsCell,exists_eq_left]
    exact or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (ih _ _)))


theorem extra_template :
    ∃ (Φ : Template) (K : Bool → Template) (B : Bool → FO),
      (∀ n, Closed (expand Φ K B n)) ∧
      ∀ n V, (expand Φ K B n).eval V (fun _ => []) ↔ UnaryFormula.Extra M (input ls V) n := by
  obtain ⟨restart,first⟩ := symbol ls (fun s => s = .row true)
  obtain ⟨K,B,iter⟩ := unary_test ls M
  let Φ := Context.everywhere (.implies restart (.next false .hole))
  refine ⟨Φ.close,K.compile,B.compile,fun n => ?_,fun n V => ?_⟩
  · unfold expand
    rw [K.iter_compile]
    exact Φ.closed _ (unary_scoped _)
  · have eq : expand Φ.close K.compile B.compile n = (Φ.fill (K.iter B n)).close := by
      simp only [expand,K.iter_compile,Context.close,Template.insert,Context.insert_compile,Unary.close]
    rw [eq,Unary.closed,Context.everywhere_eval]
    exact forall_congr' (fun u =>
      (Context.implies_eval ..).trans (imp_congr (first V u) (iter n V (u ++ [false]))))

variable (p : List Pilot.Op) (m : Nat)

theorem domains :
    ∃ (Φ : Template) (K : Bool → Template) (B : Bool → FO),
      (∀ n, Closed (expand Φ K B n)) ∧
      ∀ n T, RawGuard ((raw (TM.alphabet p m)).decode T) →
        (Restricted (expand Φ K B n) T ↔ Domain p m n T) := by
  obtain ⟨D,cl,defn⟩ := restrict_formula (TM.alphabet p m) (safety (TM.row p m free))
  obtain ⟨Φ,K,B,closedAt,test⟩ := extra_template (TM.alphabet p m) (TM.system p m)
  refine ⟨.conj D Φ,K,B,fun n i e => Or.elim e (cl i) (closedAt n i),fun n T gd => ?_⟩
  rw [Domain,Domains.correct]
  change Restricted (FO.conj D (expand Φ K B n)) T ↔ (safety (fibers p m n)).Accepts _
  rw [fiber_guard p m n _ gd,← defn]
  have aux (X) := test n (assign T X X X X)
  unfold input at aux
  simp only [assign] at aux
  constructor
  · rintro ⟨X,h,extra⟩
    exact ⟨⟨X,h⟩,(aux X).mp extra⟩
  · rintro ⟨⟨X,h⟩,extra⟩
    exact ⟨X,h,(aux X).mpr extra⟩

end Cost.Machine.Shape.Five.External
