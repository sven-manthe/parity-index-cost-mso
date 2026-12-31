import Cost.Width
import Cost.MachineBounds

/-! Plug the same binary game, independently of the machine, into
both bounds. The domains and the four blocks here are semantic. -/
namespace Cost.Machine
open Row

variable {α C : Type}

theorem row_width : Width (α := α) H where
  mono _ _ _ _ le v := H.mono le v
  upper _ _ gd k diff := H.upper k gd diff
  exact_width _ _ gd _ w := H.exact_width gd w

variable (M : System α C) (E : Inputs) (t x : Nat)

theorem game_time :
    (Uniform M H E t → Bound M E t) ∧ (Bound M E t → Uniform M H E (3*(t+2)+1)) :=
  row_width.time M E t

theorem fixed_finite (T : Tree (α × Bool)) (restart : Addr → Bool) :
    Fixed H T restart (T.len []) ∧ J M H T restart (T.len []) :=
  finite (fun T _ => H.finite T) T restart

theorem game_witness {x j n : Nat} (hn : 1 ≤ n) (e : E x j) (run : Runs M x j n) :
    ∃ T restart, Regular T restart ∧ Domain M T restart E ∧ Guarded T restart ∧
      (∀ b, Fixed H T restart b ↔ n ≤ b) ∧ (∀ b, G M T restart b ↔ min j n ≤ b) :=
  row_width.time_witness hn e run

theorem compare :
    (Dominated M (fiber x) (Fixed H) (J M H) ↔ ∀ j, Halts M x j) ∧
    (Equivalent M (fiber x) (Fixed H) (J M H) ↔ ∀ j, Halts M x j) :=
  ⟨row_width.domination_iff M x,row_width.equivalence_iff M x⟩

abbrev Input (α : Type) := Tree (α × Bool) × (Addr → Bool)

open Row.Binary

def Blocks (b : Nat) :=
  ∀ i : Input α, ∃ X : Deco, ∀ U, ∃ Z,
    (Domain M i.1 i.2 E ∧ Guarded i.1 i.2 →
      Legal i.1 X ∧ (Game.Valid (joint i.1 X) U → Game.PathWitness (joint i.1 X) U start Z)) ∧
      AtMost Z b

theorem blocks_iff (b : Nat) : Blocks M E b ↔ Uniform M H E b := by
  let D (i : Input α) := Domain M i.1 i.2 E ∧ Guarded i.1 i.2
  unfold Blocks
  rw [← Game.four_blocks (fun i : Input α => joint i.1) D (fun i => Legal i.1) start b]
  constructor
  · intro test T restart dom gd _
    exact test (T,restart) ⟨dom,gd⟩
  · rintro h ⟨T,restart⟩ ⟨dom,gd⟩
    exact h T restart dom gd gd.guard

theorem singleton_blocks :
    (∃ b, Blocks M (singleton x) b) ↔ Halts M x 0 := by
  simp only [blocks_iff]
  exact row_width.singleton_iff M x

end Cost.Machine
