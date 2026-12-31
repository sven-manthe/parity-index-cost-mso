import Index.ClosedPath

/-! Composition for arrivals, then the online selector of arbitrary
finite width. -/
namespace Index.Selection.Arena
open Round Classical
noncomputable section

variable {α : Type} {A : Arena α} {w n m j t : Nat} {M S : Machine α}

theorem fresh_handles (left : A.Valid (w+1) n (j*A.h) M)
    (right : A.Valid w m t S) (hn : 0 < n)
    (main : A.HandlesClosed M (w+1) j) (side : A.Handles S w j) :
    A.Handles (A.fresh (j*A.h+A.h) n M S) (w+1) (j+1) := by
  intro z N p C tr
  let v := j*A.h+A.h
  let inMain := fun i => front n (p i) (z.node i) > 0
  have mainIn (i : Nat) (hi : N ≤ i) (hm : inMain i) :
      A.mainBatch n (p i) (C i) (z.incoming i) :=
    ⟨tr.input i hi,_,z.parent i,hm⟩
  have stays (i : Nat) (hi : N ≤ i) (hm : inMain i) : inMain (i+1) := by
    unfold inMain
    rw [tr.evolve i hi,tr.follow i hi]
    exact main_live left hn (tr.size _ hi) (mainIn i hi hm)
  unfold Path.layers
  rw [Layers]
  by_cases enters : ∃ i ≥ N, inMain i
  · obtain ⟨r,hr,inR⟩ := enters
    have always (i : Nat) (hi : r ≤ i) : inMain i := by
      induction hi with
      | refl => exact inR
      | step h ih => exact stays _ (Nat.le_trans hr h) ih
    let restart := fun i => ¬ A.continues v n (p (r+i)) (C (r+i))
    refine Or.inr (Or.inl ⟨r,restart,?_,?_,?_⟩)
    · intro i
      apply z.inner (i := r+i)
      rw [tr.follow _ (by omega)]
      exact main_route left (tr.size _ (by omega)) (mainIn _ (by omega) (always _ (by omega)))
    · intro i bad
      apply z.strict (i := r+i)
      rw [tr.follow _ (by omega)]
      exact restart_strict (mainIn _ (by omega) (always _ (by omega))) bad
    · rintro ⟨k,hk⟩
      have cont (i : Nat) (hi : r+k ≤ i) : A.continues v n (p i) (C i) := by
        obtain ⟨a,rfl⟩ : ∃ a, i = r+a := ⟨i-r,by omega⟩
        exact Classical.byContradiction (hk a (by omega))
      apply main (N := r+k) (p := fun i => front n (p i))
        (C := fun i => A.mainBatch n (p i) (C i))
      · constructor
        · exact fun i hi => main_width (tr.size i (by omega))
        · exact fun i hi => (tr.finite i (by omega)).sub (fun _ hx => hx.1)
        · exact fun i hi x hx => tr.legal i (by omega) x hx.1
        · exact fun i hi => mainIn i (by omega) (always i (by omega))
        · intro i hi
          rw [tr.evolve _ (by omega)]
          exact continued_front left (tr.size _ (by omega)) (cont i hi)
        · intro i hi
          rw [tr.follow i (by omega)]
          exact main_go (cont i hi) (mainIn i (by omega) (always i (by omega)))
      · exact fun _ _ _ hy => hy.2
  · have out (i : Nat) (hi : N ≤ i) : ¬inMain (i+1) :=
      fun hm => enters ⟨i+1,by omega,hm⟩
    have rest (i : Nat) (hi : N ≤ i) :
        A.continues v n (p i) (C i) ∧ A.sideBatch v n (p i) (C i) (z.incoming i) ∧
        z.node (i+1) = (S (back n (p i)) (A.sideBatch v n (p i) (C i))).go (z.incoming i) := by
      have no := out i hi
      unfold inMain at no
      rw [tr.evolve i hi,tr.follow i hi] at no
      rw [tr.follow i hi]
      exact stays_side left hn (tr.size i hi) (tr.input i hi) no
    apply Or.inl
    apply side (N := N) (p := fun i => back n (p i))
      (C := fun i => A.sideBatch v n (p i) (C i))
    constructor
    · exact fun i hi => side_width (tr.size i hi) (rest i hi).1
    · exact fun i hi => (tr.finite i hi).sub (fun _ hx => hx.1)
    · exact fun i hi x hx => tr.legal i hi x hx.1
    · exact fun i hi => (rest i hi).2.1
    · intro i hi
      rw [tr.evolve i hi]
      exact continued_back left right (tr.size i hi) (rest i hi).1
    · exact fun i hi => (rest i hi).2.2

theorem handles_more (main : A.Handles M w j) : A.Handles M w (j+1) := by
  intro z N p C tr
  unfold Path.layers
  rw [Layers]
  exact .inl (main tr)

def selector (A : Arena α) : Nat → Machine α
  | 0 => fun _ _ => ⟨fun _ => 0,id⟩
  | w+1 =>
    let S := A.selector w
    let B := A.closed (2*w*A.h + A.h) S
    A.fresh ((2*w+1)*A.h + A.h) (1+(2^w-1)) B S

theorem width_zero {C : Batch α} (hw : A.width C 0) (x : α) : ¬C x := by
  obtain ⟨xs,le,inc⟩ := hw
  have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [this] using inc x

theorem selector_spec (A : Arena α) (w : Nat) :
    A.Valid w (2^w-1) (2*w*A.h) (A.selector w) ∧ A.Handles (A.selector w) w (2*w) := by
  induction w with
  | zero =>
    constructor
    · intro p C hw
      refine ⟨fun _ => Nat.zero_le _,fun x hx => ?_,fun x y hx => ?_,
        fun x hx => (width_zero hw x hx).elim,fun x hx => (width_zero hw x hx).elim,
        fun x hx => (width_zero hw x hx).elim,fun x hx => ?_⟩ <;> exact (Nat.lt_irrefl 0 hx).elim
    · intro z N p C tr
      exact (width_zero (tr.size N (Nat.le_refl _)) _ (tr.input N (Nat.le_refl _))).elim
  | succ w ih =>
    have main := closed_valid ih.1 (Nat.le_add_right _ A.h)
    have cap : 2^(w+1)-1 = 1+(2^w-1)+(2^w-1) := by
      have := Nat.pow_pos (n := w) (show 0 < 2 by omega)
      rw [Nat.pow_succ]
      omega
    rw [selector,cap,show 2*(w+1)=2*w+1+1 by omega,Nat.succ_mul (2*w+1)]
    refine ⟨fresh_valid main ih.1 (by omega) (by rw [Nat.succ_mul (2*w)]; omega) (by rw [Nat.succ_mul (2*w)]; omega),?_⟩
    intro z N p C tr
    exact fresh_handles (j := 2*w+1) (by rw [Nat.succ_mul (2*w)]; exact main) ih.1 (by omega) (closed_handles ih.1 ih.2) (handles_more ih.2) tr
/-- Routing lemma for arbitrary finite batches. The two equalities on
the tail cover the extension and the redirection separately. No bound
on the number of different indices is assumed. -/
theorem routing (A : Arena α) (w : Nat) (room : (4*w+1)*A.h+2 ≤ A.K) :
    A.Valid w (2^w-1) (2*w*A.h) (A.selector w) ∧
    ∀ {z : Path A} {N p C}, Track z (A.selector w) w N p C →
      StreamSafe A.d A.h z.action z.hit →
      (∀ i, ∃ B, Ceiling A.K (2*w*A.h) A.d (z.raw i) B) →
      Eventually (fun i => ¬z.hit i ∧
        A.stamp (z.incoming i) = A.stamp (z.node (i+1)) ∧
        A.stamp (z.node (i+1)) = A.stamp (z.node i)) := by
  obtain ⟨valid,handles⟩ := A.selector_spec w
  refine ⟨valid,fun tr safe finite => ?_⟩
  have space : 2*w*A.h+2*w*A.h < A.K := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at room
    rw [Nat.mul_assoc]
    omega
  exact Layers.progress (handles tr) safe space (Nat.le_refl _) finite

end
end Index.Selection.Arena
