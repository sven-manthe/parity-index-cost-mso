import Index.FreshPath

/-! Multi-rank routing. Reuse the numerical comparison, pools and
arbitrary-arrival construction of the single-rank proof. The data used
for a rank maximum are independent of all numerical comparisons. -/
namespace Cost.Routing
open Index Index.Round Index.Selection Index.Selection.Arena

variable {α : Type}

structure Data (α : Type) where
  num : Arena α
  pr : α → Nat
  rank : Nat → Arena α

namespace Data
variable (A : Data α)

/-- Entry c means even priority 2c. A fresh arrival has no parent.
For each recursive palette, edges above the top are fresh as well. -/
def cut (s : Nat) : Arena α :=
  { A.num with parent := fun y => if A.pr y ≤ 2*s then A.num.parent y else none }

def Legal (t : Nat) (y : α) := ∀ c < t, ∀ x, A.num.parent y = some x → A.pr y ≤ 2*c →
  (A.rank c).below ((A.rank c).stamp y) ((A.rank c).stamp x) ∧
  (A.pr y = 2*c → (A.rank c).lt ((A.rank c).stamp y) ((A.rank c).stamp x))

structure Path where
  node : Nat → α
  incoming : Nat → α
  action : Nat → Action
  parent : ∀ i, A.num.parent (incoming i) = some (node i)
  update : ∀ i, A.num.raw (incoming i) =
    candidate A.num.K action (fun j => A.num.raw (node j)) i

variable {A}
namespace Path
def raw (z : A.Path) (i : Nat) := A.num.raw (z.node i)
def settles (z : A.Path) (c : Nat) := Eventually fun i =>
    A.pr (z.incoming i) < 2*c ∧
    (A.rank c).stamp (z.incoming i) = (A.rank c).stamp (z.node i) ∧
    (A.rank c).stamp (z.node (i+1)) = (A.rank c).stamp (z.node i)

structure Safe (z : A.Path) (v : Nat) : Prop where
  stream : StreamSafe A.num.d A.num.h z.action (fun _ => True)
  room : v+v < A.num.K
  finite : ∀ i, ∃ B, Ceiling A.num.K v A.num.d (z.raw i) B

theorem Safe.relax {z : A.Path} {u v} (h : z.Safe v) (le : u ≤ v) : z.Safe u :=
  ⟨h.stream,by have := h.room; omega,fun i => finite_weaken le (h.finite i)⟩

theorem stable {z : A.Path} {u N : Nat} {bad : Nat → Prop} (safe : z.Safe (u+A.num.h))
    (inner : ∀ i ≥ N, A.num.better u (z.incoming i) (z.node (i+1)))
    (strict : ∀ i ≥ N, bad i → ¬ A.num.better (u+A.num.h) (z.node (i+1)) (z.incoming i)) :
    ∃ r ≥ N, ∀ i ≥ r, ¬bad i := by
  have quiet : Eventually (fun i => ¬bad (N+i)) := by
    apply main_stable (raw := fun i => z.raw (N+i)) (safe.stream.tail N) safe.room
      (fun _ _ => safe.finite _)
    · intro i
      have h := inner (N+i) (by omega)
      unfold better at h
      rw [z.update] at h
      exact h
    · intro i b
      have h := strict (N+i) (by omega) b
      unfold better at h
      rw [z.update] at h
      exact h
  obtain ⟨j,h⟩ := quiet
  refine ⟨N+j,by omega,fun i hi => ?_⟩
  have := h (i-N) (by omega)
  simpa only [Nat.add_sub_of_le (by omega : N ≤ i)] using this

end Path

structure Track (z : A.Path) (M : Machine α) (w t N : Nat)
    (p : Nat → Pool α) (C : Nat → Batch α) : Prop where
  size : ∀ i ≥ N, A.num.width (C i) w
  finite : ∀ i ≥ N, covered (C i)
  legal : ∀ i ≥ N, ∀ x, C i x → A.Legal t x
  input : ∀ i ≥ N, C i (z.incoming i)
  evolve : ∀ i ≥ N, p (i+1) = (M (p i) (C i)).pool
  follow : ∀ i ≥ N, z.node (i+1) = (M (p i) (C i)).go (z.incoming i)

variable (A)
def Handles (M : Machine α) (w t v : Nat) :=
  ∀ {z : A.Path} {N p C}, Track z M w t N p C → z.Safe v →
    ∀ c < t, (∀ i ≥ N, A.pr (z.incoming i) ≤ 2*c) → z.settles c

def Closed (M : Machine α) (w s v : Nat) :=
  ∀ {z : A.Path} {N p C}, Track z M w (s+1) N p C → (A.cut s).FromPool N p C →
    z.Safe v → ∀ c < s+1, (∀ i ≥ N, A.pr (z.incoming i) ≤ 2*c) → z.settles c

theorem cut_valid {w n v s : Nat} {M : Machine α} :
    (A.cut s).Valid w n v M ↔ A.num.Valid w n v M := by
  constructor <;> intro ok p C hw <;>
    exact ⟨(ok p C hw).cap,(ok p C hw).selected,(ok p C hw).unique,(ok p C hw).live,
      (ok p C hw).state,(ok p C hw).compare,(ok p C hw).fixed⟩

end Data
end Cost.Routing
