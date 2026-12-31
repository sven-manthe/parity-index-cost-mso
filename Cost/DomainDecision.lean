import Cost.DomainLower
import Cost.DomainPipes
import Cost.DomainTable
import Cost.DomainLargeRooted

/-! Appendix B. All five rows, effective witnesses in either direction
and the presentation-independent treewidth characterization. -/
namespace Index.Domain
open Factor Lower
variable {l : Nat} {P : Aut l} {q x y : P.Q}

private theorem variable_source (h : (tests P).schema.Even q x) :
    retained P q ∧ varies P q := by
  obtain ⟨r,i,j,_,lt,eq,_,_,_,_,walk⟩ := h
  have v := (walk i (Nat.le_refl _) lt).1.1
  rw [eq] at v
  exact Bool.and_eq_true_iff.mp v

private def splitAt (b : Bool) {a : Fin l}
    (h : P.delta a q (if b then y else x) (if b then x else y))
    (X : Pipe P x q) (Y : Pipe P y q) : Split P q where
  swap := b
  x d := if d then y else x
  label := a
  step := by cases b <;> exact h
  arm d := by cases d; exact X; exact Y

private theorem double_split (step : (tests P).schema.T q x y)
    (left : (tests P).schema.Even q x) (right : (tests P).schema.Even q y) :
    ∃ C : Split P q, Allowed C false := by
  obtain ⟨a,h⟩ := retained_step step
  obtain ⟨X,hx⟩ := even_pipe left
  obtain ⟨Y,hy⟩ := even_pipe right
  exact ⟨splitAt false (a := a) (trim_step P h).2.2.2 X Y,hx,fun _ => hy⟩

private theorem mixed_exclusion (b : Bool)
    (step : (tests P).schema.T q (if b then y else x) (if b then x else y))
    (left : (tests P).schema.Even q x) (right : (tests P).schema.Reach y q) :
    ¬ Every P 0 2 := by
  obtain ⟨a,h⟩ := retained_step step
  obtain ⟨X,hx⟩ := even_pipe left
  obtain ⟨Y⟩ := reach_pipe right
  obtain ⟨kept,varied⟩ := variable_source left
  exact (splitAt b (a := a) (trim_step P h).2.2.2 X Y).mixed kept varied ⟨hx,by simp⟩

variable (P)

theorem necessity : Necessity P := by
  constructor
  · intro every
    apply (tests P).noMixed_iff.mpr
    intro q x y step
    exact ⟨fun left _ right => mixed_exclusion false step left right every,
      fun right _ left => mixed_exclusion true step right left every⟩
  · intro a w every
    apply (tests P).noDouble_iff.mpr
    intro q x y step left right
    obtain ⟨C,h⟩ := double_split step left right
    obtain ⟨kept,varied⟩ := variable_source left
    exact C.double kept varied h a w every

/-- Theorem 31, for all nonempty intervals [a,a+w]. -/
theorem classification (a w : Nat) : Every P a w ↔ tableCondition P a w :=
  table_criterion P (necessity P) a w

theorem decision (a w : Nat) : tableTest P a w ↔ Every P a w :=
  tableTest_iff P (necessity P) a w

def obstructionAut (a w : Nat) (no : tableTest P a w = false) :=
  tableObstruction P (necessity P) a w no

theorem obstructionAut_spec (a w : Nat) (no : tableTest P a w = false) :
    (∀ t, (obstructionAut P a w no).accepts t → P.accepts t) ∧
    ¬ HasIndex (obstructionAut P a w no) a w :=
  tableObstruction_spec P (necessity P) a w no

/-- Proposition 32. The bound ranges over regular members and allows
a different generator of each tree. -/
theorem width_criterion : (tests P).noDouble ↔ BoundedWidth P := by
  refine ⟨noDouble_width P,fun bounded => (tests P).noDouble_iff.mpr ?_⟩
  intro q x y step left right
  obtain ⟨C,h⟩ := double_split step left right
  obtain ⟨kept,varied⟩ := variable_source left
  exact C.unbounded kept varied h bounded

theorem mixed_criterion : (tests P).noMixed ↔ BoundedWidth P ∧ HasIndex P 1 1 :=
  table_mixed_width P (necessity P) (fun Q => (width_criterion Q).mpr)

end Index.Domain
