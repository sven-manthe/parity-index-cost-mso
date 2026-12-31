import Index.Labeling
import Cost.Sites

/-! Address semantics of the single charged set in Section 2. -/
namespace Cost.Sep
open Index Index.Factor

def segment (U : Addr → Bool) (u v : Addr) :=
  u <+: v ∧ ∀ x, U x = true → (u <+: x ∧ u.length < x.length) → ¬ (x <+: v)

def Peak (U : Addr → Bool) (y u : Addr) (f : Addr → Nat) (p : Nat) :=
  (∃ v, (v <+: y ∧ v.length < y.length) ∧ segment U u v ∧ f v = p) ∧
  ∀ v, (v <+: y ∧ v.length < y.length) → segment U u v → f v ≤ p

def Bad (U : Addr → Bool) (f g : Addr → Nat) :=
  ∃ (y : Addr) (p e : Nat), p%2 = 1 ∧ e%2 = 0 ∧ (∃ u, U u = true) ∧
    ∀ u, U u = true → (u <+: y ∧ u.length < y.length) ∧ Peak U y u f p ∧ Peak U y u g e

end Cost.Sep
