import Cost.DomainDecision
import Index.Tables

/-! A finite-table interface stated with the same acceptance definition
as the original index problem. All computations consume and return
finite data. The negative output is independent of the query A. -/
namespace Index.Table
open Domain
variable {l : Nat} (D A : Table l) (a w : Nat)

def allSublanguages :=
  ∀ X : Table l, (∀ t, X.accepts t → D.accepts t) →
    ∃ B, equivalentIn B X a w

def domainTest := tableTest D.read a w

theorem domainTest_iff : D.domainTest a w ↔ D.allSublanguages a w := by
  rw [domainTest,decision]
  constructor
  · intro h X sub
    obtain ⟨B,hB⟩ := h X.read (by simpa only [accepts_iff] using sub)
    exact ⟨write B,(eq_read ..).mp (by rwa [read_write])⟩
  · intro h X sub
    obtain ⟨B,hB⟩ := h (write X) (by
      simp only [← accepts_iff,read_write]
      exact sub)
    exact ⟨B.read,by simpa only [read_write] using (eq_read ..).mpr hB⟩

/-- On success give the requested intersection at the target index.
On failure give a regular sublanguage outside the target class. -/
def domainSolve : Table l :=
  if h : D.domainTest a w = true then write (tableCompile D.read A.read a w)
  else write (obstructionAut D.read a w (Bool.eq_false_iff.mpr h))

theorem domainSolve_yes (yes : D.domainTest a w) :
    (D.domainSolve A a w).inside a w ∧
    ∀ t, (D.domainSolve A a w).accepts t ↔ D.accepts t ∧ A.accepts t := by
  rw [domainSolve,dite_eq_left yes]
  obtain ⟨inside,language⟩ := tableCompile_spec D.read A.read a w yes
  constructor
  · change (write _).read.inside a w
    rwa [read_write]
  · simpa only [← accepts_iff,read_write] using language

theorem domainSolve_no (no : D.domainTest a w = false) :
    (∀ t, (D.domainSolve A a w).accepts t → D.accepts t) ∧
    ¬ ∃ B, equivalentIn B (D.domainSolve A a w) a w := by
  rw [domainSolve,dite_eq_right (Bool.eq_false_iff.mp no)]
  obtain ⟨sub,absent⟩ := obstructionAut_spec D.read a w no
  refine ⟨?_,?_⟩
  · simpa only [← accepts_iff,read_write] using sub
  · rintro ⟨B,hB⟩
    exact absent ⟨B.read,by simpa only [read_write] using (eq_read ..).mpr hB⟩

end Index.Table
