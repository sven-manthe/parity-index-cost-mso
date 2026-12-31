import Index.Factor

/-! Explicit, deliberately padded bounds for the goal in Theorem 13.
No dependence on the input tree, its markings, the moves, or the replies. -/
namespace Index.Factor

structure Bounds where
  memory : Nat
  corr : Nat → Nat

def budget (states colors h : Nat) := ((4 * states + 1) * h + 2) ^ colors

/-- Count *all* source colors as an upper bound on the number of odd digits.
The entry copies for an odd top label double the states and reserve two
extra colors for a greatest even priority. The even case adds an accumulator
(including empty), then slots and one dead state. -/
def bounds (lo : Nat) : Nat → Nat → Nat → Bounds
  | 0, n, c => ⟨2^n, fun h => max h (budget n c h)⟩
  | w+1, n, c =>
    if (lo + (w+1)) % 2 = 1 then
      let lower := bounds lo w (2*n) (c+2)
      ⟨1 + lower.memory, lower.corr⟩
    else
      let aug := n * (c+1)
      let slots := aug * (2^aug - 1)
      let lower := bounds lo w (slots+1) c
      ⟨1 + slots * lower.memory, fun h =>
        let d := max h (lower.corr h)
        max d (2 * budget aug c d + 2)⟩

theorem budget_mono {a b : Nat} (hab : a ≤ b) (n c : Nat) :
    budget n c a ≤ budget n c b :=
  Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ hab) _) _

private theorem max_mono {a b c d : Nat} (ha : a ≤ b) (hc : c ≤ d) :
    max a c ≤ max b d := by omega

theorem bounds_spec (lo w n c : Nat) :
    let b := bounds lo w n c
    0 < b.memory ∧ (∀ h, h ≤ b.corr h) ∧ (∀ a d, a ≤ d → b.corr a ≤ b.corr d) := by
  induction w generalizing n c with
  | zero =>
    simp only [bounds]
    exact ⟨Nat.pow_pos (by decide),fun _ => Nat.le_max_left _ _,
      fun _ _ hab => max_mono hab (budget_mono hab n c)⟩
  | succ w ih =>
    rw [bounds]
    split
    · exact ⟨Nat.add_pos_left (by decide) _, (ih (2*n) (c+2)).2⟩
    · refine ⟨Nat.add_pos_left (by decide) _,fun _ => ?_,fun a d had => ?_⟩
      · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      · let aug := n*(c+1)
        let slots := aug * (2^aug - 1)
        have h := max_mono had ((ih (slots+1) c).2.2 a d had)
        exact max_mono h
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (budget_mono h aug c)) 2)

/-- Alternative recurrence from the original proof. The section-wise
construction establishes its own formula in Index.Assembly. -/
def ExplicitSpoiling : Prop :=
  ∀ G : Game, let b := bounds G.lo G.width G.states G.colors
              Works G b.memory b.corr

theorem sufficient (e : ExplicitSpoiling) : SimultaneousSpoiling :=
  fun G => ⟨_,_,e G⟩
end Index.Factor
