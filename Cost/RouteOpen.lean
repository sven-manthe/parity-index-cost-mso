import Cost.RouteClosed

/-! The open procedure treats extensions above its palette as fresh
arrivals. On the tail under consideration every actual extension has a
parent in the truncated palette. -/
namespace Cost.Routing.Data
open Index Index.Round Index.Selection Index.Selection.Arena Classical

variable {α : Type} {A : Data α} {s w n m u : Nat} {M S : Machine α}

theorem fresh_handles (left : A.num.Valid (w+1) n u M)
    (right : A.num.Valid w m u S) (hn : 0 < n)
    (main : A.Closed M (w+1) s u) (side : A.Handles S w (s+1) u) :
    A.Handles ((A.cut s).fresh (u+A.num.h) n M S) (w+1) (s+1) (u+A.num.h) := by
  intro z N p C tr safe c hc top
  let B := A.cut s
  let v := u+A.num.h
  have small := safe.relax (Nat.le_add_right u A.num.h)
  have l : B.Valid (w+1) n u M := (A.cut_valid).mpr left
  have t : B.Valid w m u S := (A.cut_valid).mpr right
  have width (i) (hi : N ≤ i) : B.width (C i) (w+1) := tr.size i hi
  let inMain := fun i => front n (p i) (z.node i) > 0
  have mainIn (i : Nat) (hi : N ≤ i) (hm : inMain i) :
      B.mainBatch n (p i) (C i) (z.incoming i) := by
    refine ⟨tr.input i hi,_,?_,hm⟩
    have bound : A.pr (z.incoming i) ≤ 2*s := by have := top i hi; omega
    simp [B,cut,bound,z.parent]
  have stays (i : Nat) (hi : N ≤ i) (hm : inMain i) : inMain (i+1) := by
    unfold inMain
    rw [tr.evolve i hi,tr.follow i hi]
    exact main_live l hn (width _ hi) (mainIn i hi hm)
  by_cases enters : ∃ i ≥ N, inMain i
  · obtain ⟨r,hr,inR⟩ := enters
    have always (i : Nat) (hi : r ≤ i) : inMain i := by
      induction hi with
      | refl => exact inR
      | step h ih => exact stays _ (Nat.le_trans hr h) ih
    let restart := fun i => ¬ B.continues v n (p i) (C i)
    have inner (i) (hi : r ≤ i) : A.num.better u (z.incoming i) (z.node (i+1)) := by
      rw [tr.follow i (by omega)]
      exact main_route l (width i (by omega)) (mainIn i (by omega) (always i hi))
    have strict (i) (hi : r ≤ i) (bad : restart i) :
        ¬A.num.better v (z.node (i+1)) (z.incoming i) := by
      rw [tr.follow i (by omega)]
      exact restart_strict (M := M) (S := S) (mainIn i (by omega) (always i hi)) bad
    obtain ⟨k,hk,quiet⟩ := Path.stable safe inner strict
    have cont (i : Nat) (hi : k ≤ i) : B.continues v n (p i) (C i) :=
      Classical.byContradiction (quiet i hi)
    refine main (N := k) (p := fun i => front n (p i))
      (C := fun i => B.mainBatch n (p i) (C i)) ?_ ?_ small c hc (fun i hi => top i (by omega))
    · constructor
      · exact fun i hi => main_width (width i (by omega))
      · exact fun i hi => (tr.finite i (by omega)).sub (fun _ hx => hx.1)
      · exact fun i hi x hx => tr.legal i (by omega) x hx.1
      · exact fun i hi => mainIn i (by omega) (always i (by omega))
      · intro i hi
        rw [tr.evolve _ (by omega)]
        exact continued_front l (width i (by omega)) (cont i hi)
      · intro i hi
        rw [tr.follow i (by omega)]
        exact main_go (cont i hi) (mainIn i (by omega) (always i (by omega)))
    · exact fun _ _ _ hy => hy.2

  · have out (i : Nat) (hi : N ≤ i) : ¬inMain (i+1) :=
      fun hm => enters ⟨i+1,by omega,hm⟩
    have rest (i : Nat) (hi : N ≤ i) :
        B.continues v n (p i) (C i) ∧ B.sideBatch v n (p i) (C i) (z.incoming i) ∧
        z.node (i+1) = (S (back n (p i)) (B.sideBatch v n (p i) (C i))).go (z.incoming i) := by
      have no := out i hi
      unfold inMain at no
      rw [tr.evolve i hi,tr.follow i hi] at no
      rw [tr.follow i hi]
      exact stays_side l hn (width i hi) (tr.input i hi) no
    refine side (N := N) (p := fun i => back n (p i))
      (C := fun i => B.sideBatch v n (p i) (C i)) ?_ small c hc top
    constructor
    · exact fun i hi => side_width (width i hi) (rest i hi).1
    · exact fun i hi => (tr.finite i hi).sub (fun _ hx => hx.1)
    · exact fun i hi x hx => tr.legal i hi x hx.1
    · exact fun i hi => (rest i hi).2.1
    · intro i hi
      rw [tr.evolve i hi]
      exact continued_back l t (width i hi) (rest i hi).1
    · exact fun i hi => (rest i hi).2.2

end Cost.Routing.Data
