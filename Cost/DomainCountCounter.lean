import Cost.DomainSingleton
import Index.Least
import PilotCandidates

/-! Effective obstruction extraction from a negative answer to the
universal sublanguage question. Enumeration has a proved termination
argument but carries no useful running time estimate. -/
namespace Index.Domain
open Pilot.Finite
variable {l : Nat} (P : Aut l) (lo w : Nat)

private def validObstruction (A : Aut l) :=
  subsetTest guidableComplement Limit.trees.adapt A P && !Algorithms.indexTest A lo w

private theorem validObstruction_iff (A : Aut l) :
    validObstruction P lo w A ↔ (∀ t, A.accepts t → P.accepts t) ∧ ¬ HasIndex A lo w := by
  rw [validObstruction,Bool.and_eq_true,subset_iff,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,Algorithms.index_iff]
  rfl

private def scan {l : Nat} (k : Nat) :=
  (List.range (k+1)).flatMap fun n => (candidates l n 0 k).map Table.read

private theorem scan_complete (A : Aut l) :
    ∃ k B, B ∈ scan (l := l) k ∧ ∀ t, B.accepts t ↔ A.accepts t := by
  let xs := (List.finRange A.states).map A.priority
  let k := A.states + xs.sum
  have bound : A.inside 0 k := by
    intro q
    have le (ys : List Nat) (m) (mem : m ∈ ys) : m ≤ ys.sum := by
      induction ys with
      | nil => cases mem
      | cons x ys ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp mem with rfl|a
        · omega
        · have := ih a; omega
    have := le xs (A.priority q) (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)
    unfold k
    omega
  have inside : (Table.write A).inside 0 k := by
    change (Table.write A).read.inside 0 k
    rwa [Table.read_write]
  obtain ⟨T,mem,spec⟩ := complete _ inside
  refine ⟨k,T.read,List.mem_flatMap.mpr ⟨A.states,List.mem_range.mpr ?_,
    List.mem_map.mpr ⟨T,mem,rfl⟩⟩,?_⟩
  · unfold k; omega
  · intro t
    rw [Table.accepts_iff,spec,← Table.accepts_iff,Table.read_write]

private theorem scan_success (no : ¬ Every P lo w) :
    ∃ k, (scan k).any (validObstruction P lo w) := by
  apply Classical.byContradiction
  intro absent
  apply no
  intro A sub
  obtain ⟨k,B,mem,eq⟩ := scan_complete A
  apply Classical.byContradiction
  intro fail
  apply absent
  refine ⟨k,List.any_eq_true.mpr ⟨B,mem,(validObstruction_iff ..).mpr
    ⟨fun t b => sub t ((eq _).mp b),?_⟩⟩⟩
  rintro ⟨X,r,h⟩
  exact fail ⟨X,r,fun t => (h t).trans (eq t)⟩

/-- This search is valid at *any* target interval. Its sole prerequisite
is a proof that some regular sublanguage fails the requested index. -/
def counterexample (no : ¬ Every P lo w) :
    {A : Aut l // (∀ t, A.accepts t → P.accepts t) ∧ ¬ HasIndex A lo w} :=
  let k := Least.find _ (scan_success P lo w no)
  let witness := (scan k.val).find? (validObstruction P lo w)
  have ok : witness.isSome :=
    List.find?_isSome.mpr (List.any_eq_true.mp k.property.1)
  ⟨witness.get ok,(validObstruction_iff ..).mp (List.find?_some (Option.some_get ok).symm)⟩

end Index.Domain
