import Cost.MachineRoutes

/-! Regular tests for the index comparisons at a chosen digit.
For a Yes we need an unflagged cell from the last digit through
the cell just before the selected slot. Equality means that only
the last digit is unflagged in this interval. -/
namespace Cost.Machine.Shape
open Index.Round Row

variable {α : Type} (T : Tree (α × Bool)) (r : Addr) (p j : Nat)

def HasBlank :=
  ∃ h, p ≤ h ∧ h < j ∧ T.flag r h = false

def JustHere :=
  T.flag r p = false ∧ ∀ h, p < h → h < j → T.flag r h = true

theorem yes_index :
    (∃ d, Effective T r ⟨true,j⟩ d ∧ p+2 ≤ d) ↔ HasBlank T r p j := by
  constructor
  · rintro ⟨d,h,big⟩
    simp only [Effective,↓reduceIte] at h
    rcases h.2.1 with eq|⟨lt,f,_⟩
    · omega
    · exact ⟨d-2,by omega,lt,f⟩
  · rintro ⟨h,lo,hi,flag⟩
    obtain ⟨k,⟨lt,f⟩,greatest⟩ := greatest_nat
      (p := fun i => i < j ∧ T.flag r i = false) (b := j)
      ⟨h,hi,flag⟩ (fun _ x => Nat.le_of_lt x.1)
    have := greatest h ⟨hi,flag⟩
    refine ⟨k+2,?_,by omega⟩
    simp only [Effective,↓reduceIte]
    exact ⟨by omega,.inr ⟨lt,f,by omega⟩,
      fun i il fail => Nat.add_le_add_right (greatest i ⟨il,fail⟩) 2⟩

theorem yes_equal (late : p < j) :
    Effective T r ⟨true,j⟩ (p+2) ↔ JustHere T r p j := by
  simp only [Effective,↓reduceIte,Nat.add_sub_cancel]
  constructor
  · rintro ⟨_,eq,all⟩
    rcases eq with eq|⟨_,unflag,_⟩
    · omega
    · refine ⟨unflag,fun i pi ij => ?_⟩
      cases h : T.flag r i with
      | true => rfl
      | false => have := all i ij h; omega
  · rintro ⟨f,none⟩
    refine ⟨by omega,.inr ⟨late,f,by omega⟩,fun i ij flag => ?_⟩
    by_cases pi : p < i
    · rw [none i pi ij] at flag
      contradiction
    · omega

theorem noIndex :
    (∃ d, Effective T r ⟨false,j⟩ d ∧ p+2 ≤ d) ↔ p+2 ≤ j := by
  simp [Effective]

theorem legal_iff (X : Deco) :
    Legal T X ↔ ∀ r, Live T r → ∀ p e, X r = .test p e →
      e.slot < T.len r ∧ p < e.slot ∧
        (if e.yes then HasBlank T r p e.slot else p+2 ≤ e.slot) := by
  constructor
  · rintro h a live i ⟨y,k⟩ test
    obtain ⟨late,v,eff⟩ := h a live i _ test
    refine ⟨v.1,late,?_⟩
    cases y with
    | true => exact (yes_index ..).mp eff
    | false => exact (noIndex ..).mp eff
  · rintro h a live i ⟨y,k⟩ test
    obtain ⟨lt,late,ok⟩ := h a live i _ test
    refine ⟨late,⟨lt,fun _ => Nat.lt_of_le_of_lt (Nat.zero_le _) late⟩,?_⟩
    cases y with
    | true => exact (yes_index ..).mpr ok
    | false => exact (noIndex ..).mpr ok

end Cost.Machine.Shape
