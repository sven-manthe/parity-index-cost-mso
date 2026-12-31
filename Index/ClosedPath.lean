import Index.Track

/-! Derive the closed layer of the path certificate from actual
transitions. On the stable tail the outside pool is the same recursive
copy at every level, including the first diversion after a hit. -/
namespace Index.Selection.Arena
open Round Classical
noncomputable section

variable {α : Type} {A : Arena α} {z : Path A}
  {w n v u j N r : Nat} {M : Machine α}
  {p : Nat → Pool α} {C : Nat → Batch α}

theorem Track.present (tr : Track z M w N p C) (ok : A.Valid w n v M)
    {i : Nat} (hi : N < i) : p i (z.node i) > 0 ∧ A.raw (z.node i) < A.K^A.d := by
  cases i with
  | zero => omega
  | succ i =>
    have act := tr.picked ok (i := i) (by omega)
    exact ⟨act,(tr.legal i (by omega) _ (tr.fromBatch ok (by omega) act)).1⟩

theorem protected_tail (tr : Track z (A.closed v M) (w+1) N p C)
    (ok : A.Valid w n u M) (le : u ≤ v) (late : N < r)
    (fixed : ∀ i ≥ r, A.high (p i) = A.high (p r)) :
    ∀ i ≥ r, A.protectedAt v (p i) (C i) := by
  intro i hi
  obtain ⟨x,hx,he⟩ := (tr.greatest (closed_valid ok le) (i := i+1) (by omega)).1
  rw [fixed _ (by omega),← fixed i hi] at he
  rw [tr.evolve _ (by omega)] at hx
  exact protected_of_survivor hx he

theorem closed_handles (ok : A.Valid w n (j*A.h) M) (recurs : A.Handles M w j) :
    A.HandlesClosed (A.closed (j*A.h+A.h) M) (w+1) (j+1) := by
  intro z N p C tr ancestry
  let v := j*A.h+A.h
  have good := closed_valid ok (show j*A.h ≤ v by unfold v; omega)
  obtain ⟨r,late,fixed⟩ := tr.stable good ancestry
  have prot := protected_tail tr ok (Nat.le_add_right _ _) late fixed
  let old := fun i => A.stamp (z.node (r+i)) = A.high (p r)
  -- Count even a rank-dropping blank from the group as a possible
  -- contact. It can leave the group but cannot be routed back into it.
  have oldInput (i : Nat) :
      A.stamp (z.incoming (r+i)) = A.high (p (r+i)) → oldIn (shift z.hit r) old i := by
    intro eq
    have prev := (tr.present good (i := r+i) (by omega)).1
    have le := (tr.greatest good (i := r+i) (by omega)).2 _ prev
    have down := (tr.legal (r+i) (by omega) _ (tr.input _ (by omega))).2 _ (z.parent _)
    rw [← eq] at le
    have same : A.stamp (z.node (r+i)) = A.stamp (z.incoming (r+i)) := by
      rcases le with e|e
      · exact e
      rcases down with f|f
      · exact f.symm
      exact (A.irreflexive _ (A.trans e f)).elim
    exact ⟨same.trans (eq.trans (fixed _ (by omega))),fun h => by
      have drop := z.later (r+i) h
      rw [same] at drop
      exact A.irreflexive _ drop⟩
  have oldOutput (i : Nat) :
      A.stamp (((A.closed v M) (p (r+i)) (C (r+i))).go (z.incoming (r+i))) =
        A.high (p (r+i)) ↔ old (i+1) := by
    unfold v
    rw [← tr.follow _ (by omega),fixed _ (by omega)]
    rfl
  have outside (i : Nat) (no : ¬contact (shift z.hit r) old i) :
      A.younger v (p (r+i)) (C (r+i)) (z.incoming (r+i)) ∧
      z.node (r+i+1) = (M (back 1 (p (r+i)))
        (A.younger v (p (r+i)) (C (r+i)))).go (z.incoming (r+i)) := by
    have h := closed_outer ok (tr.size _ (by omega)) (prot (r+i) (by omega))
      (tr.input _ (by omega))
      (fun he => no (.inl (oldInput i he)))
      (fun he => no (.inr ((oldOutput i).mp he)))
    exact ⟨h.1,(tr.follow _ (by omega)).trans h.2⟩
  obtain ⟨x,_,he⟩ := (tr.greatest good late).1
  have strict (i : Nat) (ne : A.stamp (z.incoming (r+i)) ≠ A.high (p (r+i)))
      (out : old (i+1)) :
      ¬A.better v (z.node (r+i+1)) (z.incoming (r+i)) := by
    rw [tr.follow _ (by omega)]
    exact closed_strict ok (tr.size _ (by omega)) (prot (r+i) (by omega))
      (tr.input _ (by omega)) ne ((oldOutput i).mpr out)
  unfold Path.layers
  rw [Layers]
  refine Or.inr (Or.inr ⟨r,A.raw x,old,?_,?_,?_⟩)
  · constructor
    · intro i ho
      exact A.same (ho.trans he.symm)
    · exact fun i => tr.routed good (i := r+i) (by omega)
    · intro i div
      exact z.strict (i := r+i) (strict i (fun eq => div.1 (oldInput i eq)) div.2)
    · intro i no
      obtain ⟨hy,eq⟩ := outside i no
      apply z.inner (i := r+i)
      rw [eq]
      exact (ok _ _ (younger_width (tr.size _ (by omega)) (prot _ (by omega)))).compare _ hy
  · intro i ho ho' blank
    have eq : A.stamp (z.node (r+i+1)) = A.stamp (z.node (r+i)) := ho'.trans ho.symm
    refine ⟨?_,eq⟩
    have hi : A.stamp (z.incoming (r+i)) = A.high (p (r+i)) := by
      apply Classical.byContradiction
      intro ne
      apply strict i ne ho'
      unfold better
      rw [z.blank _ blank,A.same eq]
      exact Routes.refl
    exact hi.trans ((fixed _ (by omega)).trans ho'.symm)
  · rintro ⟨m,hm⟩
    have rest (i : Nat) (hi : r+m ≤ i) :
        A.younger v (p i) (C i) (z.incoming i) ∧
        z.node (i+1) = (M (back 1 (p i)) (A.younger v (p i) (C i))).go (z.incoming i) := by
      obtain ⟨a,rfl⟩ : ∃ a, i = r+a := ⟨i-r,by omega⟩
      exact outside a (fun h => h.elim (fun ho => hm a (by omega) ho.1) (hm _ (by omega)))
    apply recurs (N := r+m) (p := fun i => back 1 (p i))
      (C := fun i => A.younger v (p i) (C i))
    constructor
    · exact fun i hi => younger_width (tr.size i (by omega)) (prot i (by omega))
    · exact fun i hi => (tr.finite i (by omega)).sub (fun _ hx => hx.1.1)
    · exact fun i hi x hx => tr.legal i (by omega) x hx.1.1
    · exact fun i hi => (rest i hi).1
    · intro i hi
      rw [tr.evolve _ (by omega)]
      exact closed_back ok (tr.size i (by omega)) (prot i (by omega))
    · exact fun i hi => (rest i hi).2
end
end Index.Selection.Arena
