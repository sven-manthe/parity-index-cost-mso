import Index.Guide.GTree

/-! Guidable complementation from deterministic observers on words
and positional responses on trees and products. Only the observer
construction is needed to compute the complement transition table. -/
namespace Index.Guide
open Factor

namespace Response
variable {l : Nat} (Y : Aut l) (M : Determinizer)

def build := tree Y (M.make (test Y))

theorem accepts_run {t : InputTree l} {f : Addr → Row Y}
    {α : (build Y M).Assignment} (h : Follows Y (M.make (test Y)) t f α) :
    (build Y M).Accepting t α ↔ ¬ Bad Y t f := by
  refine h.accepting.trans ?_
  rw [bad_iff]
  simp only [M.correct (test Y) rfl, not_exists]

theorem disjoint (t : InputTree l) (hy : (build Y M).accepts t) : ¬Y.accepts t := by
  obtain ⟨α, accept⟩ := hy
  obtain ⟨f, follows⟩ := follows_iff.mp accept.1
  exact fun good => (accepts_run Y M follows).mp accept (bad_of_accepts Y t f good)

theorem correct (S : Spoilers Y) (t : InputTree l) :
    (build Y M).accepts t ↔ ¬Y.accepts t := by
  refine ⟨disjoint Y M t, fun no => ?_⟩
  obtain ⟨f, safe⟩ := S.tree t no
  obtain ⟨α, follows⟩ := exists_follows Y (M.make (test Y)) t f
  exact ⟨α,(accepts_run Y M follows).mpr safe⟩

theorem guides (S : Spoilers Y) : (build Y M).Guidable := by
  let D := M.make (test Y)
  refine ⟨root Y D, (initial Y D _).mpr rfl, fun q => (initial Y D q).mp, ?_⟩
  intro B sub
  obtain ⟨g,avoid⟩ := S.product B (fun t yes => disjoint Y M t (sub t yes))
  let guide : (build Y M).Guide B :=
    { start := root Y D
      out := fun q a s x y d => child Y D q a (g s a x y) d }
  refine ⟨guide, rfl, ?_⟩
  intro t α β accepting guided
  let f := fun u => g (β u) (t u) (β (u++[false])) (β (u++[true]))
  have h : Follows Y D t f α := guided
  exact (accepts_run Y M h).mpr (avoid t β accepting)

end Response

def complement (M : Determinizer) (S : ∀ {l} (Y : Aut l), Spoilers Y) : Complement where
  build Y := Response.build Y M
  start Y := Response.root Y (M.make (Response.test Y))
  initial Y := (Response.initial Y (M.make (Response.test Y)) _).mpr rfl
  guides Y := Response.guides Y M (S Y)
  correct Y := Response.correct Y M (S Y)

end Index.Guide
