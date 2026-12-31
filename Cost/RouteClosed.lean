import Cost.RouteSplit

namespace Cost.Routing.Data
open Index Index.Round Index.Selection Index.Selection.Arena Classical

variable {α : Type} {A : Data α} {s v w n m u N r : Nat} {L R M : Machine α}
  {p : Nat → Pool α} {C : Nat → Batch α} {z : A.Path}

namespace Track

theorem mem (tr : Track z M w (s+1) N p C) (ok : A.num.Valid w n v M)
    {i : Nat} (hi : N ≤ i) {y : α} (hy : p (i+1) y > 0) : C i y := by
  rw [tr.evolve _ hi] at hy
  exact (ok _ _ (tr.size _ hi)).selected _ hy

theorem present (tr : Track z M w (s+1) N p C) (ok : A.num.Valid w n v M)
    {i : Nat} (hi : N < i) : p i (z.node i) > 0 := by
  cases i with
  | zero => omega
  | succ i =>
    have h : N ≤ i := by omega
    rw [tr.evolve _ h,tr.follow _ h]
    exact (ok _ _ (tr.size _ h)).live _ (tr.input _ h)

theorem highest (tr : Track z M w (s+1) N p C) (ok : A.num.Valid w n v M)
    {i : Nat} (hi : N < i) : (A.rank s).maximum (p i) ((A.rank s).high (p i)) := by
  cases i with
  | zero => omega
  | succ i =>
    have h : N ≤ i := by omega
    obtain ⟨xs,mem⟩ := covered.list ((tr.finite _ h).sub
      (E := fun x => p (i+1) x > 0) (fun _ hx => tr.mem ok h hx))
    exact high_spec xs mem ⟨_,tr.present ok hi⟩

theorem stable (tr : Track z M w (s+1) N p C) (ok : A.num.Valid w n v M)
    (ancestry : (A.cut s).FromPool N p C) :
    ∃ r > N, ∀ i ≥ r, (A.rank s).high (p i) = (A.rank s).high (p r) := by
  let B := A.rank s
  have step (i : Nat) (hi : N+1 ≤ i) : B.below (B.high (p (i+1))) (B.high (p i)) := by
    obtain ⟨y,hy,eq⟩ := (tr.highest ok (i := i+1) (by omega)).1
    have mem := tr.mem ok (i := i) (by omega) hy
    obtain ⟨x,edge,hx⟩ := ancestry i (by omega) y mem
    simp [cut] at edge
    rw [← eq]
    exact ((tr.legal i (by omega) y mem s (by omega) x edge.2 edge.1).1).trans
      ((tr.highest ok hi).2 x hx)
  obtain ⟨r,hr,fixed⟩ := rank_tail B.wf (fun i => B.high (p i)) (N+1) step
  exact ⟨r,hr,fun i hi => (fixed i hi).1⟩

theorem old_parent (tr : Track z M w (s+1) N p C) (ok : A.num.Valid w n v M)
    {i : Nat} (hi : N < i) (hiPr : A.pr (z.incoming i) ≤ 2*s)
    (old : A.Old s (p i) (z.incoming i)) :
    A.Old s (p i) (z.node i) ∧ A.pr (z.incoming i) < 2*s := by
  obtain ⟨down,strict⟩ := tr.legal i (by omega) _ (tr.input _ (by omega))
    s (by omega) _ (z.parent _) hiPr
  have up := (tr.highest ok hi).2 _ (tr.present ok hi)
  unfold Old at *
  rw [old] at down strict
  have eq : (A.rank s).stamp (z.node i) = (A.rank s).high (p i) := by
    rcases up with same | lt
    · exact same
    rcases down with same | lt'
    · exact same.symm
    exact False.elim ((A.rank s).irreflexive _ ((A.rank s).trans lt lt'))
  refine ⟨eq,Nat.lt_of_le_of_ne hiPr (fun hit => ?_)⟩
  have drop := strict hit
  rw [eq] at drop
  exact (A.rank s).irreflexive _ drop

end Track


theorem closed_handles (left : A.num.Valid (w+1) n u L) (right : A.num.Valid w m u R)
    (pos : 0 < n) (inside : A.Handles L (w+1) s u) (outside : A.Handles R w (s+1) u) :
    A.Closed (A.closed s (u+A.num.h) n L R) (w+1) s (u+A.num.h) := by
  intro z N p C tr ancestry safe c hc top
  let v := u+A.num.h
  have le : u ≤ v := Nat.le_add_right _ _
  have ok := closed_valid (s := s) left right pos le
  have small := safe.relax le
  obtain ⟨r,late,fixed⟩ := tr.stable ok ancestry
  have res (i : Nat) (hi : r ≤ i) : A.reserve s v (p i) (C i) := by
    obtain ⟨x,hx,he⟩ := (tr.highest ok (i := i+1) (by omega)).1
    rw [fixed _ (by omega),← fixed i hi] at he
    rw [tr.evolve _ (by omega)] at hx
    exact reserved_of_survival hx he
  let bad i := ¬ A.num.better v (z.node (i+1)) (z.incoming i)
  have inner (i) (hi : r ≤ i) : A.num.better u (z.incoming i) (z.node (i+1)) := by
    rw [tr.follow i (by omega)]
    exact (effects left right le (tr.size _ (by omega)) (res i hi) (tr.input _ (by omega))).1
  obtain ⟨k,rk,good⟩ := Path.stable (bad := bad) safe inner (fun _ _ h => h)
  let old i := A.Old s (p i) (z.node i)
  have casesAt (i) (hi : k ≤ i) :
      (A.old s (p i) (C i) (z.incoming i) ∧ old (i+1) ∧
        z.node (i+1) = (L (front n (p i)) (A.old s (p i) (C i))).go (z.incoming i)) ∨
      (A.young s v (p i) (C i) (z.incoming i) ∧ ¬old (i+1) ∧
        z.node (i+1) = (R (back n (p i)) (A.young s v (p i) (C i))).go (z.incoming i)) := by
    have result := (effects left right le (tr.size _ (by omega)) (res i (by omega))
      (tr.input i (by omega))).2
    have eq := tr.follow i (by omega)
    rw [← eq] at result
    have h : old (i+1) ↔ A.Old s (p i) (z.node (i+1)) := by
      unfold old Old
      rw [fixed _ (by omega),fixed i (by omega)]
    rw [h]
    exact result.imp_right (fun step => step.resolve_right (good i hi))
  have parent (i) (hi : k ≤ i) (h : A.old s (p i) (C i) (z.incoming i)) :
      old i ∧ A.pr (z.incoming i) < 2*s :=
    tr.old_parent ok (by omega) (by have := top i (by omega); omega) h.2
  by_cases gone : ∃ i ≥ k, ¬old i
  · obtain ⟨j,hj,out⟩ := gone
    have never (i) (hi : j ≤ i) : ¬old i := by
      induction hi with
      | refl => exact out
      | @step i hi ih =>
        rcases casesAt i (Nat.le_trans hj hi) with a|b
        · exact False.elim (ih (parent i (Nat.le_trans hj hi) a.1).1)
        · exact b.2.1
    have rightAt (i) (hi : j ≤ i) :=
      (casesAt i (by omega)).resolve_left (fun h => never _ (by omega) h.2.1)
    refine outside (N := j) (p := fun i => back n (p i))
      (C := fun i => A.young s v (p i) (C i)) ?_ small c hc (fun i hi => top i (by omega))
    constructor
    · exact fun i hi => young_width (tr.size i (by omega)) (res i (by omega))
    · exact fun i hi => (tr.finite i (by omega)).sub (fun _ hx => hx.1.1)
    · exact fun i hi x hx => tr.legal i (by omega) x hx.1.1
    · exact fun i hi => (rightAt i hi).1
    · intro i hi
      rw [tr.evolve _ (by omega)]
      exact (halves left right (tr.size i (by omega)) (res i (by omega))).2
    · exact fun i hi => (rightAt i hi).2.2
  have always (i) (hi : k ≤ i) : old i := Classical.byContradiction fun h => gone ⟨i,hi,h⟩
  have leftAt (i) (hi : k ≤ i) :=
    (casesAt i hi).resolve_right (fun h => h.2.1 (always _ (by omega)))
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hc) with eq|lt
  · subst c
    refine ⟨k,fun i hi => ⟨(parent i hi (leftAt i hi).1).2,?_,?_⟩⟩
    · exact (leftAt i hi).1.2.trans (always i hi).symm
    · exact (always (i+1) (by omega)).trans
        ((fixed (i+1) (by omega)).trans ((fixed i (by omega)).symm.trans (always i hi).symm))
  refine inside (N := k) (p := fun i => front n (p i))
    (C := fun i => A.old s (p i) (C i)) ?_ small c lt (fun i hi => top i (by omega))
  constructor
  · exact fun i hi => old_width (tr.size i (by omega))
  · exact fun i hi => (tr.finite i (by omega)).sub (fun _ hx => hx.1)
  · exact fun i hi x hx d hd => tr.legal i (by omega) x hx.1 d (by omega)
  · exact fun i hi => (leftAt i hi).1
  · intro i hi
    rw [tr.evolve _ (by omega)]
    exact (halves left right (tr.size i (by omega)) (res i (by omega))).1
  · exact fun i hi => (leftAt i hi).2.2

end Cost.Routing.Data
