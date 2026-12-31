import Index.Word

/-! Exact threshold versions of the infima and supremum. No interchange
of the quantifiers for the table and the origin is made. -/
namespace Index.Factor.Cost
open Optimized Word
variable {G : Game} {m h : Nat} {t : Tree G} {R : Pos G → Prop}

/-- The infimum of game values at marked starts is at most h. -/
def gameCap (t : Tree G) (R : Pos G → Prop) (h : Nat) :=
  ∃ x, R x ∧ EveWins t x h

/-- The supremum over legal decorations of the infimum of the branch
costs is at most h. -/
def tableCap (t : Tree G) (R : Pos G → Prop) (h : Nat) :=
  ∀ T : Table G (labels G.states G.colors (targetSize G)+1),
    Legal t T → Cheap t R T 0 h

theorem upper (win : gameCap t R h) : tableCap t R h := by
  obtain ⟨x,mark,w⟩ := win
  intro T legal
  exact cheap_iff.mpr (fun bad => incompatible legal (bad x mark) w)

theorem lower (cap : tableCap t R h) : gameCap t R ((bound G).corr h) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨init,T,legal,bad⟩ := section_spoiling G t h
  apply sound (cap _ (legal.dispatch init))
  intro x mark
  have lost : ¬EveWins t x ((bound G).corr h) := fun win => fail ⟨x,mark,win⟩
  exact (bad x lost).dispatch.weaken (Nat.le_max_right _ _)

/-- Uniformity over arbitrary sets of inputs with arbitrary markings.
An empty marking yields no finite cap on either side. -/
theorem bounded_iff (X : Tree G → (Pos G → Prop) → Prop) :
    (∃ h, ∀ t R, X t R → gameCap t R h) ↔
    (∃ h, ∀ t R, X t R → tableCap t R h) :=
  ⟨fun ⟨h,ok⟩ => ⟨h,fun t R x => upper (ok t R x)⟩,
   fun ⟨h,ok⟩ => ⟨(bound G).corr h,fun t R x => lower (ok t R x)⟩⟩

end Index.Factor.Cost
