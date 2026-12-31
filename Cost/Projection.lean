import Cost.ProjectionCoding

/-! The projected cost at each cap and its uniform equivalence with
the existentially decorated private game. -/
namespace Cost.Projection
open Index
open Code

structure Source (l w : Nat) where
  game : Cost.Game
  root : Fin game.states
  label : Fin l → Decoration w → Fin game.letters

variable {l w : Nat} (F : Source l w)

def Source.machine : STree (pairLetters l).elems.length :=
  oneSet (GameWord.tree F.game F.root) F.label

def Source.privateCap (t : InputTree l) (D : Address → Decoration w) (b : Nat) :=
  F.game.Wins (joint F.label t D) b ([],F.root)

def Source.cap (t : InputTree l) (X : Address → Bool) (k : Nat) :=
  ¬ F.machine.high (paired t X) k

def Source.projectGame (t : InputTree l) (b : Nat) :=
  ∃ D, F.privateCap t D b

def Source.project (t : InputTree l) (k : Nat) :=
  ∃ X, F.cap t X k

theorem Source.machine_buchi :
    ∀ q x m d, let p := F.machine.priority q x m d; p = 1 ∨ p = 2 :=
  oneSet_priorities _ _ (GameWord.tree_priorities F.game F.root)

theorem Source.upward {t : InputTree l} {D : Address → Decoration w} {b : Nat}
    (win : F.privateCap t D b) (X : Address → Bool) (hx : decode X = D) :
    F.cap t X (GameWord.up F.game F.root b) := by
  intro high
  have score := (oneSet_high t X _).mp high
  rw [hx] at score
  exact GameWord.exclude F.game F.root win score

theorem Source.downward {t : InputTree l} {X : Address → Bool} {k : Nat}
    (small : F.cap t X k) : F.privateCap t (decode X) (GameWord.down F.game F.root k) := by
  apply (GameWord.game_buchi F.game F.root).2 k
  exact fun high => small ((oneSet_high t X k).mpr high)

theorem Source.finite
    (fallback : ∀ t D, ∃ b, F.privateCap t D b) :
    ∀ t X, ∃ k, F.cap t X k := by
  intro t X
  obtain ⟨b,hb⟩ := fallback t (decode X)
  exact ⟨_,F.upward hb X rfl⟩

theorem Source.project_up {t : InputTree l} {b : Nat}
    (small : F.projectGame t b) : F.project t (GameWord.up F.game F.root b) := by
  obtain ⟨D,win⟩ := small
  exact ⟨encode D,F.upward win (encode D) (decode_encode D)⟩

theorem Source.project_down {t : InputTree l} {k : Nat}
    (small : F.project t k) : F.projectGame t (GameWord.down F.game F.root k) := by
  obtain ⟨X,win⟩ := small
  exact ⟨decode X,F.downward win⟩

theorem Source.project_bounded (D : InputTree l → Prop) :
    (∃ k, ∀ t, D t → F.project t k) ↔ ∃ b, ∀ t, D t → F.projectGame t b :=
  ⟨fun ⟨_,bd⟩ => ⟨_,fun t dom => F.project_down (bd t dom)⟩,
   fun ⟨_,bd⟩ => ⟨_,fun t dom => F.project_up (bd t dom)⟩⟩

end Cost.Projection
