import Std

/-! Compare the ordinal ranks of a well-founded relation by recursive
comparison of the trees of strict descendants. -/
namespace Index.Payment

universe u

variable {C : Type u} {r : C → C → Prop}

noncomputable def rankLE (wf : WellFounded r) (a b : C) : Prop :=
  wf.fix (C := fun _ => C → Prop)
    (fun x smaller y => ∀ x' (hx : r x' x), ∃ y', r y' y ∧ smaller x' hx y') a b

theorem rankLE_unfold (wf : WellFounded r) (a b : C) :
    rankLE wf a b ↔ ∀ a', r a' a → ∃ b', r b' b ∧ rankLE wf a' b' := by
  unfold rankLE
  rw [WellFounded.fix_eq]

def rankLT (wf : WellFounded r) (a b : C) : Prop :=
  ∃ b', r b' b ∧ rankLE wf a b'

theorem rankLE_refl (wf : WellFounded r) (a : C) : rankLE wf a a := by
  induction a using wf.induction with
  | h a ih =>
    rw [rankLE_unfold]
    intro b hb
    exact ⟨b, hb, ih b hb⟩

theorem rankLE_trans (wf : WellFounded r) {a b c : C}
    (hab : rankLE wf a b) (hbc : rankLE wf b c) : rankLE wf a c := by
  induction a using wf.induction generalizing b c with
  | h a ih =>
    rw [rankLE_unfold] at hab hbc ⊢
    intro a' ha'
    obtain ⟨b', hb', hab'⟩ := hab a' ha'
    obtain ⟨c', hc', hbc'⟩ := hbc b' hb'
    exact ⟨c', hc', ih a' ha' hab' hbc'⟩

theorem rankLE_or_rankLT (wf : WellFounded r) (a b : C) :
    rankLE wf a b ∨ rankLT wf b a := by
  classical
  induction b using wf.induction generalizing a with
  | h b ih =>
    by_cases h : rankLE wf a b
    · exact Or.inl h
    · right
      rw [rankLE_unfold] at h
      simp only [Classical.not_forall] at h
      obtain ⟨a', ha', hh⟩ := h
      refine ⟨a', ha', (rankLE_unfold wf b a').mpr ?_⟩
      intro b' hb'
      exact (ih b' hb' a').resolve_left (fun hle => hh ⟨b', hb', hle⟩)

theorem rankLT_of_le_lt (wf : WellFounded r) {a b c : C}
    (hab : rankLE wf a b) (hbc : rankLT wf b c) : rankLT wf a c := by
  obtain ⟨c', hc', hbc'⟩ := hbc
  exact ⟨c', hc', rankLE_trans wf hab hbc'⟩

theorem rankLT_of_lt_le (wf : WellFounded r) {a b c : C}
    (hab : rankLT wf a b) (hbc : rankLE wf b c) : rankLT wf a c := by
  obtain ⟨b', hb', hab'⟩ := hab
  obtain ⟨c', hc', hbc'⟩ := (rankLE_unfold wf b c).mp hbc b' hb'
  exact ⟨c', hc', rankLE_trans wf hab' hbc'⟩

theorem rankLT_wf (wf : WellFounded r) : WellFounded (rankLT wf) := by
  constructor
  intro b
  suffices h : ∀ a, rankLE wf a b → Acc (rankLT wf) a from h b (rankLE_refl wf b)
  induction b using wf.induction with
  | h b ih =>
    intro a hab
    constructor
    intro a' ha'
    obtain ⟨b', hb', ha'b'⟩ := rankLT_of_lt_le wf ha' hab
    exact ih b' hb' a' ha'b'

theorem rankLT_of_step (wf : WellFounded r) {a b : C} (h : r a b) :
    rankLT wf a b := ⟨a, h, rankLE_refl wf a⟩

theorem rankLE_of_descendants (wf : WellFounded r) {a b : C}
    (h : ∀ c, r c a → r c b) : rankLE wf a b := by
  rw [rankLE_unfold]
  exact fun c hc => ⟨c, h c hc, rankLE_refl wf c⟩


theorem rankLT_irrefl (wf : WellFounded r) (a : C) : ¬ rankLT wf a a := by
  induction a using (rankLT_wf wf).induction with
  | h a ih => exact fun haa => ih a haa haa

theorem rankLE_of_lt (wf : WellFounded r)
    (tr : ∀ {a b c}, r a b → r b c → r a c) {a b : C}
    (hab : rankLT wf a b) : rankLE wf a b := by
  obtain ⟨b', hb', hab'⟩ := hab
  exact rankLE_trans wf hab' (rankLE_of_descendants wf fun _ hc => tr hc hb')

theorem rankLT_trans (wf : WellFounded r)
    (tr : ∀ {a b c}, r a b → r b c → r a c) {a b c : C}
    (hab : rankLT wf a b) (hbc : rankLT wf b c) : rankLT wf a c :=
  rankLT_of_le_lt wf (rankLE_of_lt wf tr hab) hbc

def rankSetoid (wf : WellFounded r) : Setoid C where
  r a b := rankLE wf a b ∧ rankLE wf b a
  iseqv := ⟨fun a => ⟨rankLE_refl wf a, rankLE_refl wf a⟩,
    fun h => ⟨h.2, h.1⟩,
    fun h g => ⟨rankLE_trans wf h.1 g.1, rankLE_trans wf g.2 h.2⟩⟩

abbrev Rank (wf : WellFounded r) := Quotient (rankSetoid wf)

def rank (wf : WellFounded r) (a : C) : Rank wf := Quotient.mk _ a

def Rank.lt (wf : WellFounded r) : Rank wf → Rank wf → Prop :=
  Quotient.lift₂ (rankLT wf)
    (fun _ _ _ _ ha hb => propext ⟨
      fun h => rankLT_of_lt_le wf (rankLT_of_le_lt wf ha.2 h) hb.1,
      fun h => rankLT_of_lt_le wf (rankLT_of_le_lt wf ha.1 h) hb.2⟩)

theorem Rank.lt_wf (wf : WellFounded r) : WellFounded (Rank.lt wf) := by
  constructor
  intro q
  induction q using Quotient.inductionOn with
  | _ a =>
    induction a using (rankLT_wf wf).induction with
    | h a ih =>
      constructor
      intro q
      induction q using Quotient.inductionOn with
      | _ b =>
        exact ih b

end Index.Payment
