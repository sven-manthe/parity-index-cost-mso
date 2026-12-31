import Index.Recurrent

/-! Round interface for the cyclic lower bound. Indices are zero-based.
The last compared role has index h, so the prefix has length h+1.
Words are read only up to the supplied width. -/
namespace Cost.Digits
open Index.Round

abbrev Word := Nat → Nat
structure Charges where
  a : Word
  c : Word

def Charges.d (x : Charges) (j : Nat) := min (2*x.a j) (2*x.c j+1)

def Dominates (n : Nat) (x : Charges) (p : Word) :=
  ∀ j < n, (∀ k < j, x.d k = 2*p k) → 2*p j ≤ x.d j

inductive Kind where
  | main | no | yes
deriving DecidableEq

/-- Conditions on actual charges after following the selected histories.
Earlier roles take order A on a main test and copy a on a side.
The final role takes order B, copies a, or pays from its deviating name. -/
structure Round (x y : Charges) (h : Nat) (kind : Kind) : Prop where
  earlier : ∀ j < h, x.a j ≤ y.a j ∧
    (if kind = .main then x.c j ≤ y.c j ∧ y.a j < y.c j else y.a j = y.c j)
  last : match kind with
    | .main => x.a h ≤ y.a h ∧ x.c h ≤ y.c h ∧ y.c h < y.a h
    | .no => x.a h ≤ y.a h ∧ y.a h = y.c h
    | .yes => min (x.a h) (x.c h) < y.a h ∧ y.a h = y.c h

variable {x y : Charges} {h n : Nat} {kind : Kind} {p q : Word}

theorem Round.facts (r : Round x y h kind) (j) (le : j ≤ h) :
    x.d j ≤ y.d j ∧ (y.d j % 2 = 1 ↔ j = h ∧ kind = .main) ∧
    (j = h → kind = .yes → x.d j < y.d j) := by
  by_cases eq : j = h
  · subst j
    have last := r.last
    cases kind <;> simp [Charges.d] at last ⊢ <;> omega
  · have early := r.earlier j (by omega)
    cases kind <;> simp [Charges.d,eq] at early ⊢ <;> omega

theorem initial (n : Nat) : Dominates n ⟨fun _ => 0,fun _ => 0⟩ (fun _ => 0) :=
  fun _ _ _ => Nat.zero_le _

private theorem compare (old : Dominates n x p) (r : Round x y h kind)
    (j) (jn : j < n) (jh : j ≤ h) (eq : ∀ k < j, y.d k = 2*p k) :
    2*p j ≤ x.d j := by
  apply old j jn
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have a := old k (by omega) (fun i hi => ih i hi (by omega))
    have b := (r.facts k (by omega)).1
    have := eq k hk
    omega

/-- The suffix after h can be arbitrary on a main continuation. -/
theorem main (old : Dominates n x p) (r : Round x y h .main)
    (same : ∀ j ≤ h, q j = p j) : Dominates n y q := by
  intro j jn eq
  by_cases le : j ≤ h
  · rw [same _ le]
    exact Nat.le_trans (compare old r j jn le (by
      intro k hk; rw [eq k hk,same k (by omega)])) (r.facts j le).1
  · have odd := (r.facts h (Nat.le_refl _)).2.1.mpr ⟨rfl,rfl⟩
    have := eq h (by omega)
    omega

def clear (p : Word) (h : Nat) : Word := fun j => if j ≤ h then p j else 0

theorem side_no (old : Dominates n x p) (r : Round x y h .no) :
    Dominates n y (clear p h) := by
  intro j jn eq
  by_cases le : j ≤ h
  · rw [show clear p h j = p j by simp [clear,le]]
    apply Nat.le_trans _ (r.facts j le).1
    apply compare old r j jn le
    intro k hk
    simpa [clear,show k ≤ h by omega] using eq k hk
  · simp [clear,le]

/-- Rightmost nonmaximal digit of the raw prefix, and the resulting
word after the carry and the clearing of the unused suffix. -/
def Pivot (n : Nat) (p : Word) (h i : Nat) :=
  i ≤ h ∧ p i + 1 < n ∧ ∀ j ≤ h, p j + 1 < n → j ≤ i

def inc (p : Word) (i : Nat) : Word :=
  fun j => if j < i then p j else if j = i then p j+1 else 0

theorem side_yes (old : Dominates n x p) (r : Round x y h .yes)
    (lt : h < n) (cap : ∀ j ≤ h, y.a j < n) :
    (∃ i, Pivot n p h i) ∧ ∀ i, Pivot n p h i → Dominates n y (inc p i) := by
  have diff : ∃ k, k ≤ h ∧ y.d k ≠ 2*p k := by
    apply Classical.byContradiction
    intro no
    have eq (k) (le : k ≤ h) : y.d k = 2*p k :=
      Classical.byContradiction fun ne => no ⟨k,le,ne⟩
    have := compare old r h lt (Nat.le_refl _) (fun k hk => eq k (by omega))
    have gain := (r.facts h (Nat.le_refl _)).2.2 rfl rfl
    have := eq h (Nat.le_refl _)
    omega
  obtain ⟨k,⟨kh,ne⟩,least⟩ := least_nat diff
  have same (j) (hj : j < k) : y.d j = 2*p j :=
    Classical.byContradiction fun neq => Nat.not_le_of_lt hj (least j ⟨by omega,neq⟩)
  have bound := compare old r k (by omega) kh same
  obtain ⟨up,par,_⟩ := r.facts k kh
  have even : y.d k % 2 ≠ 1 := fun e => by cases (par.mp e).2
  have gap : 2*(p k+1) ≤ y.d k := by omega
  have room : p k+1 < n := by
    have := cap k kh
    unfold Charges.d at gap
    omega
  constructor
  · obtain ⟨i,⟨ih,space⟩,last⟩ := greatest_nat
      (p := fun j => j ≤ h ∧ p j + 1 < n) ⟨k,kh,room⟩ (b := h) (fun _ a => a.1)
    exact ⟨i,ih,space,fun j le small => last j ⟨le,small⟩⟩
  rintro i ⟨_,_,last⟩ j _ eq
  have ki := last k kh room
  by_cases jk : j < k
  · simp [inc,show j < i by omega,same j jk]
  by_cases je : j = k
  · subst j
    unfold inc
    split
    · omega
    · split <;> omega
  by_cases strict : k < i
  · have e := eq k (by omega)
    simp [inc,strict] at e
    contradiction
  · have ik : i = k := by omega
    subst i
    simp [inc,jk,je]

end Cost.Digits
