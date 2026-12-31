import Cost.PrefixGenerated

/-! Appendix B. Minimum treewidth over generators of a regular tree. -/
namespace Index.Domain
open Factor
open Cost.Prefix.Deactivate (Generator)

/-- A tree decomposition of width at most w, indexed by a finite binary
tree with empty padding. An occurrence set has a highest node and contains
the entire path from it to every occurrence. All vertices are covered,
including any unreachable vertices. Edges are covered without regard to
orientation. A loop imposes no extra condition. -/
structure TreeBags {V : Type} (next : V → Bool → V) (w : Nat) where
  bag : Addr → List V
  depth : Nat
  finite : ∀ u, depth < u.length → bag u = []
  size : ∀ u, (bag u).length ≤ w+1
  top : V → Addr
  member : ∀ x, x ∈ bag (top x)
  above : ∀ x u, x ∈ bag u → top x <+: u
  between : ∀ x u v, top x <+: u → u <+: v → x ∈ bag v → x ∈ bag u
  edge : ∀ x b, ∃ u, x ∈ bag u ∧ next x b ∈ bag u

variable {l : Nat}

def WidthLE (t : InputTree l) (w : Nat) :=
  ∃ (n : Nat) (G : Generator l n), G.tree = t ∧ Nonempty (TreeBags G.next w)

def BoundedWidth (P : Aut l) :=
  ∃ w, ∀ t, P.accepts t → (∃ n, Generated t n) → WidthLE t w

end Index.Domain
