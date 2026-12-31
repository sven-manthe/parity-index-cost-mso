import Cost.MachinePacking

/-! Single-occurrence contexts. The changing test appears once inside
the implication for a valid universal input. Both contexts and the
base are fixed before the input number or the bound is quantified. -/
namespace Cost.Machine.Shape.Five
open Index Row Row.Binary

namespace Context

@[simp] theorem disj_eval (F G : Unary) (K : Context) (V : Env) (u : Address) :
    ((disj F K).fill G).eval V u ↔ F.eval V u ∨ (K.fill G).eval V u :=
  Unary.disj_eval ..

@[simp] theorem implies_eval (F G : Unary) (K : Context) (V : Env) (u : Address) :
    ((implies F K).fill G).eval V u ↔ (F.eval V u → (K.fill G).eval V u) :=
  Unary.implies_eval ..

@[simp] theorem everywhere_eval (F : Unary) (K : Context) (V : Env) (u : Address) :
    (K.everywhere.fill F).eval V u ↔ ∀ v, (K.fill F).eval V v :=
  Unary.everywhere_eval ..

end Context

def body (safe answer restart : Unary) : Context :=
  .neg (.conj answer.neg (.conj safe
    (.everywhere (.implies restart (.next false .hole)))))

def base (finish cell one : Unary) : Unary := finish.disj (cell.conj one.neg)

def step (finish cell one : Unary) : Context :=
  .disj finish (.conj cell (.conj one (.next false .hole)))

variable {α C : Type} [DecidableEq α] (ls : Listing α) (A : Safety α) (M : System α C)

omit [DecidableEq α] in
theorem unary {r : Symbol α → Prop} :
    Definable fun V u => r (Word.raw (unpack ls A V) u) :=
  (unpack_observed ls A).test (columns ls A) (fun x => r x.1.1)

omit [DecidableEq α] in
theorem iterate :
    ∃ (K : Context) (B : Unary), ∀ n V u,
      (K.iter B n).eval V u ↔
        UnaryFormula.eval M (Word.raw (unpack ls A V)) (UnaryFormula.test n) u := by
  obtain ⟨finish,fin⟩ := unary ls A (r := fun s => s = .finish)
  obtain ⟨cell,pos⟩ := unary ls A (r := fun s => ∃ b f a, s = .cell b f a)
  obtain ⟨one,read⟩ := unary ls A (r := fun s =>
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

theorem contexts :
    ∃ (Φ K : Context) (B : Unary), ∀ n V,
      (Φ.fill (K.iter B n)).eval V [] ↔ Rel A M n (unpack ls A V) := by
  have observed := unpack_observed ls A
  obtain ⟨safe,test⟩ := observed.invariant (columns ls A) Word.Safe Word.safe
  obtain ⟨answer,respond⟩ := observed.invariant (columns ls A) Word.Response (fun h => Word.response h)
  obtain ⟨restart,first⟩ := unary ls A (r := fun s => s = .row true)
  obtain ⟨K,B,iter⟩ := iterate ls A M
  refine ⟨body safe answer restart,K,B,fun n V => ?_⟩
  let F := K.iter B n
  let extra := Context.everywhere (.implies restart (.next false .hole))
  have ok : (extra.fill F).eval V [] ↔ UnaryFormula.Extra M (Word.raw (unpack ls A V)) n := by
    rw [Context.everywhere_eval]
    exact forall_congr' (fun u =>
      (Context.implies_eval ..).trans (imp_congr (first V u) (iter n V (u ++ [false]))))
  change (¬((¬answer.eval V []) ∧ safe.eval V [] ∧ (extra.fill F).eval V [])) ↔ _
  rw [respond,test,ok]
  unfold Rel
  constructor
  · intro h good
    exact Classical.byContradiction (fun no => h ⟨no,good⟩)
  · exact fun h x => x.1 (h x.2)

include ls in
/-- A finite family of first-order formulas depending only on the two
successor relations and the five set names. Exact at each threshold. -/
theorem compiled :
    ∃ (Φ K : Context) (B : Unary), ∀ n b, Tuples M A n b ↔
      ∀ T, ∃ X, ∀ U, ∃ P Z,
        (Φ.fill (K.iter B n)).close.eval (assign T X U P Z) (fun _ => []) ∧
        AtMost (fun u => Z u = true) b := by
  obtain ⟨Φ,K,B,eq⟩ := contexts ls A M
  refine ⟨Φ,K,B,fun n b => ?_⟩
  rw [← quantified_iff ls]
  simp only [Quantified,Unary.closed,eq]

open Classical in
theorem complete :
    ∃ (Φ K : Context) (B : Unary), Complete SigmaOne (Sentence Φ K B) ∧
      ¬ DecidableProblem (Sentence Φ K B) ∧ ¬ SigmaOne (fun n => ¬ Sentence Φ K B n) := by
  obtain ⟨p,m,_,bounded,_,_,undec,_,_,complement,_⟩ := binary_complete
  obtain ⟨Φ,K,B,eq⟩ := compiled (TM.alphabet p m) (domain p m) (TM.system p m)
  have same : Sentence Φ K B = Bounded p m := by
    funext n
    apply propext
    exact exists_congr fun b => (eq n b).symm.trans (Five.exact p m n b)
  refine ⟨Φ,K,B,?_⟩
  rw [same]
  exact ⟨bounded,undec,complement⟩

end Cost.Machine.Shape.Five
