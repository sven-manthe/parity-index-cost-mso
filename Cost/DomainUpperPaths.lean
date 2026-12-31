import Cost.DomainUpperMonitor
import Index.Domain.Test

/-! Edges carrying commitments in Appendix B. For [1,3] use the
edges starting an even return. For [1,2] use all edges within a
variable component. On an accepting run every variable branch
eventually takes the unique such edge under the respective test. -/
namespace Index.Domain.Upper
open Factor Round
open Factor.Odd (pref pref_succ)
variable {n : Nat} (I : Input n) (wide : Bool)

def hypothesis := if wide then I.noDouble else I.noMixed

def select (x y : Fin n) :=
  if wide then I.evenReturn x y else I.variableState y && I.reachable y x

def selected (ρ : Schema.Run n) : Edges :=
  fun u b => select I wide (ρ u) (ρ (u++[b]))

variable {ρ : Schema.Run n} {d : Word.Ray}

private theorem stretch (q : Nat → Fin n) (steps : ∀ i, I.schema.Edge (q i) (q (i+1)))
    (i j : Nat) (le : i ≤ j) : I.schema.Reach (q i) (q j) := by
  induction gap : j-i generalizing i with
  | zero => rw [show i = j by omega]; exact .refl _
  | succ k ih => exact .step (steps i) (ih (i+1) (by omega) (by omega))

/-- This needs only legality. At each sufficiently late step a
subsequent copy of its source witnesses the return. -/
theorem inside_tail (legal : I.schema.Legal ρ)
    (live : ∀ i, I.schema.V (ρ (pref d i))) :
    Eventually (fun i => selected I false ρ (pref d i) (d i) = true) := by
  let q (i) := ρ (pref d i)
  have steps (i) : I.schema.Edge (q i) (q (i+1)) := by
    refine ⟨live i,live (i+1),?_⟩
    simp only [q,pref_succ]
    cases d i
    · exact ⟨_,.inl (legal _)⟩
    · exact ⟨_,.inr (legal _)⟩
  apply Classical.byContradiction
  intro no
  have bad : Often (fun i => ¬selected I false ρ (pref d i) (d i) = true) := by
    simpa [Eventually,Often] using no
  obtain ⟨x,_,often⟩ := Selection.often_finite (xs := List.finRange n)
    (p := fun x i => q i = x ∧ ¬selected I false ρ (pref d i) (d i) = true) (by
      intro N
      obtain ⟨i,hi,h⟩ := bad N
      exact ⟨i,hi,_,List.mem_finRange _,rfl,h⟩)
  obtain ⟨i,_,start,fail⟩ := often 0
  obtain ⟨j,hj,stop,_⟩ := often (i+1)
  have back : I.schema.Reach (q (i+1)) (q i) := by
    rw [start,← stop]
    exact stretch I q steps _ _ hj
  apply fail
  simp only [selected,select,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Input.reachable_iff,
    ← pref_succ]
  exact ⟨live _,back⟩

theorem unique_tail (h : hypothesis I wide) (legal : I.schema.Legal ρ)
    (accept : I.schema.Accept ρ) (live : ∀ i, I.schema.V (ρ (pref d i))) :
    UniqueTail (selected I wide ρ) d := by
  obtain ⟨N,even⟩ := I.schema.along legal accept d live
  obtain ⟨M,back⟩ := inside_tail I legal live
  refine ⟨max N M,fun i hi => ?_⟩
  have e := even i (by omega)
  have same := back i (by omega)
  have here : selected I wide ρ (pref d i) (d i) = true := by
    cases wide
    · exact same
    · exact (I.evenReturn_iff ..).mpr e
  intro b
  constructor
  · intro step
    have tr := legal (pref d i)
    dsimp only at e step
    cases wide
    · have exclude := I.noMixed_iff.mp h _ _ _ tr
      simp only [selected,select,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
        Input.reachable_iff] at step
      cases b <;> cases dir : d i <;> first | rfl | rw [dir] at e
      · exact (exclude.2 e step.1 step.2).elim
      · exact (exclude.1 e step.1 step.2).elim
    · have exclude := I.noDouble_iff.mp h _ _ _ tr
      have other := (I.evenReturn_iff ..).mp step
      cases b <;> cases dir : d i <;> first | rfl | rw [dir] at e
      · exact (exclude other e).elim
      · exact (exclude e other).elim
  · rintro rfl
    exact here

end Index.Domain.Upper
