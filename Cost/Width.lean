import Cost.Compile
import Cost.Cycle
import Cost.LowerMain
import Cost.Upper

/-! The two estimates use the same fixed finite game. All threshold
predicates hold off the guard, hence the value there is zero. -/
namespace Cost.Row
open Binary

variable {α : Type} {T : Tree α} {b c k n : Nat}

def H (T : Tree α) (b : Nat) :=
  Guard T → ∃ X, Legal T X ∧ Game.Wins (joint T X) b start

theorem H.plan (guard : Guard T) :
    H T b ↔ ∃ X, Legal T X ∧ Nonempty (Plan T X b) :=
  ⟨fun h => by
    obtain ⟨X,l,w⟩ := h guard
    exact ⟨X,l,(exact_cap guard l b).mp w⟩,
   fun ⟨X,l,w⟩ _ => ⟨X,l,(exact_cap guard l b).mpr w⟩⟩

theorem H.mono (le : b ≤ c) (small : H T b) : H T c := by
  intro g
  obtain ⟨X,l,⟨P⟩⟩ := (H.plan g).mp small
  exact ⟨X,l,(exact_cap g l c).mpr ⟨{P with
    cap := fun s => Nat.le_trans (P.cap s) le
    length := fun s r a h sel => Nat.le_trans (P.length s r a h sel) le}⟩⟩

theorem H.finite (T : Tree α) : H T (T.len []) := by
  intro g
  let X : Deco := fun _ => .length
  have l : Legal T X := by simp [Legal,X]
  refine ⟨X,l,(exact_cap g l _).mpr ⟨⟨Bool,fun a => .row [] a,fun _ => 0,id,id,
    fun _ => rfl,fun _ => rfl,fun _ => Nat.zero_le _,?_,fun _ _ _ => False,?_,?_⟩⟩⟩
  · intro s r a eq _
    cases eq
    simp
  · intro s o z edge
    cases edge with
    | enter sel => cases sel
  · exact fun _ _ h => False.elim (h 0)

theorem H.upper (hk : 1 ≤ k) (guard : Guard T) (mismatch : Mismatches T k) :
    H T (3*(k+1)+1) := (H.plan guard).mpr (Upper.upper hk guard mismatch)

theorem H.exact_width (guard : Guard T) (U : Public T n) (b : Nat) :
    H T b ↔ n ≤ b := by
  constructor
  · intro h
    obtain ⟨_,l,p⟩ := (H.plan guard).mp h
    exact Nat.le_of_not_gt (fun lt => no_plan_below_width U guard l lt p)
  · intro le
    exact (H.finite T).mono (by rw [U.width [] .root]; exact le)

/-- Arbitrary nonempty period, independent of row width. Matching is
required only at columns actually present in the input. -/
theorem H.cycle (n : Nat) (hn : 1 ≤ n) (m : Nat) (hm : 1 ≤ m)
    (bot top : Nat → Nat → α) (matching : ∀ i j, j < n → top i j = bot (i+1) j)
    (bp : ∀ i, bot (i+m) = bot i) (tp : ∀ i, top (i+m) = top i) :
    ∃ T : Tree α, Guard T ∧ Regular T (fun r => decide (r.length % m = 0)) ∧
      (∀ r, T.len r = n) ∧ (∀ r, T.bot r = bot r.length) ∧
      (∀ r, T.top r = top r.length) ∧ ∀ b, H T b ↔ n ≤ b := by
  have g := Cycle.guard n bot top hn
  let U := Cycle.witness n bot top hn matching
  exact ⟨_,g,Cycle.regular_period n bot top hn m hm bp tp,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,H.exact_width g U⟩

theorem H.blocks (D : Tree α → Prop) (b : Nat) :
    (∀ T, D T → H T b) ↔
    (∀ T, ∃ X, ∀ U, ∃ Z,
      (D T ∧ Guard T → Legal T X ∧
        (Game.Valid (joint T X) U → Game.PathWitness (joint T X) U start Z)) ∧
      AtMost Z b) := by
  rw [← Game.four_blocks joint (fun T => D T ∧ Guard T) Legal start b]
  simp only [H,and_imp]

end Cost.Row
