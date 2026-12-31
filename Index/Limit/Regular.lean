import Index.Thresholds
import Index.Labeling

/-! Regular witnesses for the qualitative deactivation game. Only the
deactivation decision reads a counter, and only through the test k ≤ v.
The finite projection below keeps all values truncated at k. -/

namespace Index
open Factor

/-- A generator with n vertices. Unreachable vertices are allowed. -/
def Generated {l : Nat} (t : InputTree l) (n : Nat) :=
  ∃ (root : Fin n) (step : Fin n → Bool → Fin n) (label : Fin n → Fin l),
    ∀ a : Addr, label (a.foldl step root) = t a

namespace Limit.Task.Build
variable {F : Task} {x : F.V} (H : F.arena.Eve (F.beginAt x)) (k : Nat)

abbrev Small := H.S × (Fin F.ns → Fin (k+1))

def truncate (q : Cell H) : Small H k :=
  (q.1,fun c => ⟨min (q.2 c) k,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩)

def includeCell (p : Small H k) : Cell H := (p.1,fun c => (p.2 c).val)

def step (p : Small H k) (d : Bool) : Small H k :=
  truncate H k (next H k (includeCell H k p) d)

theorem step_truncate (q : Cell H) (d : Bool) :
    step H k (truncate H k q) d = truncate H k (next H k q d) := by
  apply Prod.ext
  · have eq : branch H k (includeCell H k (truncate H k q)) d = branch H k q d := by
      refine Prod.ext rfl (funext fun c => ?_)
      change decide (k ≤ min (q.2 c) k) = decide (k ≤ q.2 c)
      exact decide_eq_decide.mpr (by omega)
    exact congrArg (H.update q.1) eq
  · funext c
    apply Fin.ext
    change min (Sharp.advance (cmd H q d c) (min (q.2 c) k)) k =
      min (Sharp.advance (cmd H q d c) (q.2 c)) k
    cases cmd H q d c <;> simp only [Sharp.advance] <;> omega

theorem generated {l : Nat} (out : F.U → Fin l) :
    Generated (fun a => out (H.play (atNode H k a).1))
      (H.states.elems.length * (k+1)^F.ns) := by
  classical
  let L : Listing (Small H k) := H.states.prod (Listing.arr F.ns (.fin (k+1)))
  have size : L.elems.length = H.states.elems.length * (k+1)^F.ns := by
    simp only [L,Listing.prod_len,Listing.arr_len,Listing.fin_len]
  rw [← size]
  let r := L.code (truncate H k (root H))
  let δ := fun (i : L.Id) d => L.code (step H k (L.read i) d)
  have run (a : Addr) : L.read (a.foldl δ r) = truncate H k (atNode H k a) := by
    induction a using Labeling.snocInd with
    | nil => exact L.read_code _
    | snoc a d ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, at_child]
      unfold δ at *
      rw [Listing.read_code, ih, step_truncate]
  refine ⟨r,δ,fun i => out (H.play (L.read i).1),fun a => ?_⟩
  dsimp only
  erw [run]
  rfl

end Limit.Task.Build

namespace Limit
variable {l : Nat}

/-- A single finite winning controller, independent of k, supplies
a regular witness at each threshold. This does not bound pathwidth. -/
theorem regular_witness (S : STree l) (X : Aut l)
    (neg : trees.adapt.test S (guard X) = false) :
    ∃ C, ∀ k, ∃ t, X.accepts t ∧ S.high t k ∧
      Generated t (C * (k+1)^S.tabulate.counters) := by
  let T := S.tabulate
  let F := joint T (guard X)
  have win : F.test solver = true := by
    change (!F.test solver) = false at neg
    simpa using neg
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp win
  obtain ⟨init,yes⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨H⟩ := solver.yes F.arena (F.beginAt x) yes
  refine ⟨H.states.elems.length,fun k => ?_⟩
  obtain ⟨low,high⟩ := Joint.project_moves T (guard X) _ k x _ _ init (Task.realizes H k)
  exact ⟨_,(guard_iff ..).mp low,(S.tabulate_iff ..).mp high,
    Task.Build.generated H k (fun u => u.1)⟩
end Limit
end Index
