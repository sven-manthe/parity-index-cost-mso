import Cost.DomainAccumDecision
import Cost.DomainCount
import Cost.DomainIntervals
import Cost.DomainIntervalsWidth

/-! Appendix B, Theorem `dom:table`. Here [a,a+w] includes both endpoints.
Translation by an even number leaves [a%2,a%2+w]. Outside the singleton
rows, its upper endpoint determines which condition to use. -/
namespace Index.Domain
open Cost.Prefix (inhabitedTree inhabitedTree_iff)
variable {l : Nat} (P : Aut l)

/-- The two lower bounds used in the return rows. Neither enters the
decision procedure, the positive direction or the intersection compiler. -/
structure Necessity : Prop where
  mixed : Every P 0 2 → (tests P).noMixed
  double : ∀ a w, Every P a w → (tests P).noDouble

/-- After normalization, upper endpoint 1 gives [0,1], endpoint 2
gives [1,2] or [0,2], and larger endpoints contain [1,3]. -/
def tableCondition (a w : Nat) : Prop :=
  if w = 0 then
    if a % 2 = 0 then FiniteLanguage P else ∀ t, ¬ P.accepts t
  else if a % 2 + w = 1 then CountableLanguage P
  else if a % 2 + w = 2 then (tests P).schema.NoMixed
  else (tests P).schema.NoDouble

def tableTest (a w : Nat) : Bool :=
  if w = 0 then singletonTest P a
  else if a % 2 + w = 1 then countableTest P
  else if a % 2 + w = 2 then (tests P).noMixed
  else (tests P).noDouble

theorem tableTest_semantics (a w : Nat) :
    tableTest P a w ↔ tableCondition P a w := by
  unfold tableTest tableCondition
  by_cases singleton : w = 0
  · rw [ite_eq_left singleton,ite_eq_left singleton,singletonTest]
    split
    · exact finiteTest_iff P
    · rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,inhabitedTree_iff,not_exists]
  rw [ite_eq_right singleton,ite_eq_right singleton]
  split
  · exact countableTest_iff P
  split
  · exact (tests P).noMixed_iff
  · exact (tests P).noDouble_iff

theorem tableTest_sound (a w : Nat) (yes : tableTest P a w) : Every P a w := by
  unfold tableTest at yes
  split at yes
  next singleton => rw [singleton]; exact (singletonTest_iff ..).mp yes
  next nonsingleton =>
    split at yes
    next one =>
      rw [show w = 1 by omega]
      exact ((cobuchiTest_iff P).mp yes).translate (by omega)
    next notOne =>
      split at yes
      · exact noMixed_interval P yes (by omega)
      · exact noDouble_interval P yes (by omega)

theorem tableTest_iff (h : Necessity P) (a w : Nat) :
    tableTest P a w ↔ Every P a w := by
  refine ⟨tableTest_sound P a w,fun every => ?_⟩
  unfold tableTest
  split
  next singleton => exact (singletonTest_iff ..).mpr (singleton ▸ every)
  next nonsingleton =>
    split
    next one =>
      apply (cobuchiTest_iff P).mpr
      rw [show w = 1 by omega] at every
      exact every.translate (by omega)
    next notOne =>
      split
      · exact h.mixed (((every_canonical ..).mp every).mono (by omega) (by omega))
      · exact h.double _ _ every

theorem table_criterion (h : Necessity P) (a w : Nat) :
    Every P a w ↔ tableCondition P a w :=
  (tableTest_iff P h a w).symm.trans (tableTest_semantics P a w)

/-- Synthesize an automaton for the intersection. The positive case
cannot take the fallback branch, by `synthesize_spec`. -/
def tableCompile (A : Aut l) (a w : Nat) :=
  (synthesize P A a w).getD (empty l)

theorem tableCompile_spec (A : Aut l) (a w : Nat) (yes : tableTest P a w) :
    (tableCompile P A a w).inside a w ∧
    ∀ t, (tableCompile P A a w).accepts t ↔ P.accepts t ∧ A.accepts t := by
  obtain ⟨B,eq,spec⟩ := synthesize_spec P A (tableTest_sound P a w yes)
  rw [tableCompile,eq]
  exact spec

/-- On a negative answer the failed universal property certifies
termination of the search over ordinary finite tables. -/
def tableObstruction (h : Necessity P) (a w : Nat) (no : tableTest P a w = false) :=
  (counterexample P a w (fun e => Bool.eq_false_iff.mp no ((tableTest_iff P h a w).mpr e))).val

theorem tableObstruction_spec (h : Necessity P) (a w : Nat) (no : tableTest P a w = false) :
    (∀ t, (tableObstruction P h a w no).accepts t → P.accepts t) ∧
      ¬ HasIndex (tableObstruction P h a w no) a w :=
  (counterexample P a w (fun e => Bool.eq_false_iff.mp no ((tableTest_iff P h a w).mpr e))).property

/-- The presentation-independent version of the mixed row. The
treewidth hypothesis must also hold at the new Büchi presentation. -/
theorem table_mixed_width (h : Necessity P)
    (bound : ∀ Q : Aut l, BoundedWidth Q → (tests Q).noDouble) :
    (tests P).noMixed ↔ BoundedWidth P ∧ HasIndex P 1 1 :=
  mixed_width P (fun e => h.mixed (e.mono (by decide) (by decide))) bound

end Index.Domain
