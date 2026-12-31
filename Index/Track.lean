import Index.Fresh

/-! A trace of an online machine along a branch. Incoming sets may
omit arbitrary extensions. Only nonempty infinite paths matter. -/
namespace Index.Selection
open Round Classical
noncomputable section

variable {α : Type}

structure Path (A : Arena α) where
  node : Nat → α
  incoming : Nat → α
  action : Nat → Action
  hit : Nat → Prop
  parent : ∀ i, A.parent (incoming i) = some (node i)
  update : ∀ i, A.raw (incoming i) = candidate A.K action (fun j => A.raw (node j)) i
  blank : ∀ i, ¬hit i → A.raw (incoming i) = A.raw (node i)
  later : ∀ i, hit i → A.lt (A.stamp (incoming i)) (A.stamp (node i))

namespace Path
variable {A : Arena α} (z : Path A)
def raw (i : Nat) := A.raw (z.node i)
def faithful (i : Nat) :=
  A.stamp (z.incoming i) = A.stamp (z.node (i+1)) ∧
  A.stamp (z.node (i+1)) = A.stamp (z.node i)
def layers (j : Nat) := Layers A.K A.d A.h z.raw z.action z.hit z.faithful j
theorem inner {v i : Nat} (h : A.better v (z.incoming i) (z.node (i+1))) :
    innerAt A.K v A.d z.action z.raw i := by
  unfold Arena.better at h
  rw [z.update] at h
  exact h
theorem strict {v i : Nat} (h : ¬A.better v (z.node (i+1)) (z.incoming i)) :
    ¬ Routes A.K v A.d (z.raw (i+1)) (candidate A.K z.action z.raw i) := by
  unfold Arena.better at h
  rw [z.update] at h
  exact h
end Path

namespace Arena
variable {A : Arena α} {z : Path A} {w n v j N : Nat} {M : Machine α}
  {p : Nat → Pool α} {C : Nat → Batch α}

def covered (D : Batch α) := ∃ xs : List α, ∀ x, D x → x ∈ xs

theorem covered.sub {D E : Batch α} (h : covered D) (s : ∀ x, E x → D x) :
    covered E := by
  obtain ⟨xs,hx⟩ := h
  exact ⟨xs,fun x he => hx x (s x he)⟩

theorem covered.list {D : Batch α} (h : covered D) :
    ∃ xs : List α, ∀ x, x ∈ xs ↔ D x := by
  obtain ⟨xs,hx⟩ := h
  exact ⟨xs.filter (fun x => decide (D x)),by
    intro x
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hd => ⟨hx x hd,hd⟩⟩⟩

def legal (A : Arena α) (y : α) : Prop :=
  A.raw y < A.K^A.d ∧ ∀ x, A.parent y = some x → A.below (A.stamp y) (A.stamp x)

structure Track (z : Path A) (M : Machine α) (w N : Nat)
    (p : Nat → Pool α) (C : Nat → Batch α) : Prop where
  size : ∀ i ≥ N, A.width (C i) w
  finite : ∀ i ≥ N, covered (C i)
  legal : ∀ i ≥ N, ∀ x, C i x → A.legal x
  input : ∀ i ≥ N, C i (z.incoming i)
  evolve : ∀ i ≥ N, p (i+1) = (M (p i) (C i)).pool
  follow : ∀ i ≥ N, z.node (i+1) = (M (p i) (C i)).go (z.incoming i)

def FromPool (A : Arena α) (N : Nat) (p : Nat → Pool α) (C : Nat → Batch α) :=
  ∀ i ≥ N, ∀ y, C i y → ∃ x, A.parent y = some x ∧ p i x > 0

def Handles (A : Arena α) (M : Machine α) (w j : Nat) :=
  ∀ {z : Path A} {N p C}, Track z M w N p C → z.layers j

def HandlesClosed (A : Arena α) (M : Machine α) (w j : Nat) :=
  ∀ {z : Path A} {N p C}, Track z M w N p C →
    A.FromPool N p C → z.layers j

namespace Track
variable (tr : Track z M w N p C) (ok : A.Valid w n v M)

include tr ok

theorem picked {i : Nat} (hi : N ≤ i) : p (i+1) (z.node (i+1)) > 0 := by
  rw [tr.evolve i hi,tr.follow i hi]
  exact (ok _ _ (tr.size _ hi)).live _ (tr.input i hi)

theorem fromBatch {i : Nat} (hi : N ≤ i) {y : α} (hy : p (i+1) y > 0) : C i y := by
  rw [tr.evolve i hi] at hy
  exact (ok _ _ (tr.size _ hi)).selected y hy

theorem routed {i : Nat} (hi : N ≤ i) : innerAt A.K v A.d z.action z.raw i := by
  apply z.inner
  rw [tr.follow i hi]
  exact (ok _ _ (tr.size _ hi)).compare _ (tr.input i hi)

theorem greatest {i : Nat} (hi : N < i) : A.maximum (p i) (A.high (p i)) := by
  cases i with
  | zero => omega
  | succ i =>
    have hi : N ≤ i := by omega
    obtain ⟨xs,mem⟩ := covered.list ((tr.finite i hi).sub
      (E := fun x => p (i+1) x > 0) (fun _ hx => tr.fromBatch ok hi hx))
    exact high_spec xs mem ⟨_,tr.picked ok hi⟩

/-- Each selected occurrence has a genuine parent. Routing need not
respect the index, but the maxima of successive pools cannot increase. -/
theorem stable (closed : A.FromPool N p C) :
    ∃ r > N, ∀ i ≥ r, A.high (p i) = A.high (p r) := by
  have step (i : Nat) (hi : N+1 ≤ i) : A.below (A.high (p (i+1))) (A.high (p i)) := by
    obtain ⟨y,hy,eq⟩ := (tr.greatest ok (i := i+1) (by omega)).1
    have mem := tr.fromBatch ok (i := i) (by omega) hy
    obtain ⟨x,edge,hx⟩ := closed i (by omega) y mem
    rw [← eq]
    exact ((tr.legal i (by omega) y mem).2 x edge).trans ((tr.greatest ok hi).2 x hx)
  obtain ⟨r,hr,stable⟩ := rank_tail A.wf (fun i => A.high (p i)) (N+1) step
  exact ⟨r,hr,fun i hi => (stable i hi).1⟩

end Track
end Arena
end
end Index.Selection
