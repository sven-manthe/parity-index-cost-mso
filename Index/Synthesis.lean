import Index.Decision
import Index.Least

/-! Optional synthesis without quantitative hypotheses. The direct
procedure in Reduction does not import this module. -/
namespace Index
variable {l : Nat}

namespace Library
variable (L : Library) (X Y : Aut l) (lo w : Nat)

def fits (h : Nat) :=
  subsetTest L.complement L.domination X (L.complement.candidate Y lo w h)

theorem fits_iff (h : Nat) :
    L.fits X Y lo w h = true ↔
      ∀ t, X.accepts t → (L.complement.candidate Y lo w h).accepts t :=
  subset_iff ..

theorem success (yes : L.separationTest X Y lo w = true) :
    ∃ h, L.fits X Y lo w h = true := by
  obtain ⟨h,ok⟩ := (L.complement.reduction X Y lo w).mp
    ((L.separation_iff X Y lo w).mp yes)
  exact ⟨h,(L.fits_iff X Y lo w h).mpr
    (fun t inX => (L.complement.candidate_iff Y lo w h t).mpr (ok t inX))⟩

/-- Least sufficient cap on the chosen guidable presentation.
Minimality here has no implication about separator state count. -/
def firstCap (yes : L.separationTest X Y lo w = true) :=
  Least.find (L.fits X Y lo w) (L.success X Y lo w yes)

def synthesize : Option (Aut l) :=
  if yes : L.separationTest X Y lo w then
    some (L.complement.candidate Y lo w (L.firstCap X Y lo w yes).val)
  else none

theorem synthesize_spec :
    match L.synthesize X Y lo w with
    | none => ¬Separable X Y lo w
    | some B => Separates X Y lo w B := by
  unfold synthesize
  by_cases yes : L.separationTest X Y lo w = true
  · rw [dite_eq_left yes]
    exact L.complement.candidate_sound X Y lo w _
      ((L.fits_iff X Y lo w _).mp (L.firstCap X Y lo w yes).property.1)
  · rw [dite_eq_right yes]
    exact fun sep => yes ((L.separation_iff X Y lo w).mpr sep)

theorem no_separator :
    L.synthesize X Y lo w = none ↔ ¬Separable X Y lo w := by
  rw [← L.separation_iff,synthesize]
  split <;> simp_all

def reindex := L.synthesize X (L.complement.build X) lo w

theorem reindex_spec :
    match L.reindex X lo w with
    | none => ¬HasIndex X lo w
    | some B => Realizes X lo w B := by
  have spec := L.synthesize_spec X (L.complement.build X) lo w
  unfold reindex
  generalize L.synthesize X (L.complement.build X) lo w = result at spec ⊢
  cases result with
  | none => rw [L.index_reduction]; exact spec
  | some B => exact (L.realizes_iff X lo w B).mpr spec

end Library
end Index
