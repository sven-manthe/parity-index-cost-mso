import Index.Guide.Complement
import Index.Sharp.Word
import Index.Limit.Decide
import Index.Direct
import Index.Decision

/-! Decision and synthesis for nondeterministic max-even automata
on full ordered binary trees. The target interval includes both
endpoints and may be a singleton. -/
namespace Index.Algorithms
variable {l : Nat} (X Y : Aut l) (lo width : Nat)

-- Keep the compiled tables folded in dependent matches.
@[irreducible] def library : Library := ⟨guidableComplement,Sharp.words.adapt,Limit.trees.adapt⟩

def separationTest : Bool := library.separationTest X Y lo width
def indexTest : Bool := library.indexTest X lo width
def separatorSize := library.complement.stateCount X Y lo width
def reindexSize := separatorSize X (library.complement.build X) lo width

def separate : Option (Aut l) :=
  if separationTest X Y lo width then
    some (library.complement.direct X Y lo width)
  else none

def reindex : Option (Aut l) := separate X (library.complement.build X) lo width

theorem separation_iff :
    separationTest X Y lo width = true ↔
      ∃ B : Aut l, (∀ q, lo ≤ B.priority q ∧ B.priority q ≤ lo+width) ∧
        (∀ t, X.accepts t → B.accepts t) ∧ (∀ t, B.accepts t → ¬Y.accepts t) :=
  library.separation_iff X Y lo width

theorem index_iff :
    indexTest X lo width = true ↔
      ∃ B : Aut l, (∀ q, lo ≤ B.priority q ∧ B.priority q ≤ lo+width) ∧
        ∀ t, B.accepts t ↔ X.accepts t :=
  library.index_iff X lo width

theorem separate_spec :
    match separate X Y lo width with
    | none => ¬Separable X Y lo width
    | some B => Separates X Y lo width B := by
  unfold separate
  by_cases h : separationTest X Y lo width = true
  · rw [ite_eq_left h]
    exact (library.complement.direct_iff ..).mpr ((separation_iff ..).mp h)
  · rw [ite_eq_right h]
    exact fun sep => h ((separation_iff ..).mpr sep)

theorem no_separator :
    separate X Y lo width = none ↔ ¬Separable X Y lo width := by
  rw [← library.separation_iff]
  unfold separate separationTest
  split <;> simp_all

theorem separate_size (B : Aut l) (ok : separate X Y lo width = some B) :
    B.states = separatorSize X Y lo width := by
  unfold separate at ok
  split at ok
  · cases ok
    exact library.complement.direct_size ..
  · contradiction

theorem reindex_spec :
    match reindex X lo width with
    | none => ¬HasIndex X lo width
    | some B => Realizes X lo width B := by
  have spec := separate_spec X (library.complement.build X) lo width
  unfold reindex
  cases h : separate X (library.complement.build X) lo width with
  | none =>
    rw [h] at spec
    exact fun yes => spec ((library.index_reduction ..).mp yes)
  | some B =>
    rw [h] at spec
    exact (library.realizes_iff ..).mpr spec

theorem reindex_size (B : Aut l) (ok : reindex X lo width = some B) :
    B.states = reindexSize X lo width :=
  separate_size X (library.complement.build X) lo width B ok

def decideSeparation : Decidable (Separable X Y lo width) :=
  library.decideSeparation X Y lo width

def decideIndex : Decidable (HasIndex X lo width) :=
  library.decideIndex X lo width

end Index.Algorithms
