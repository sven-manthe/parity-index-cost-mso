import Index.Pair.Finite

/-! Reachability and positive reachability in a finite graph. -/
namespace Index.Pair.FiniteGame
variable {F : FiniteGame} {E : F.Graph} {x y z : F.V}

private theorem any_true {X : Type} (l : Listing X) (p : X → Bool) :
    l.elems.any p ↔ ∃ x, p x := by
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,l.covers x,h⟩⟩

private theorem all_true {X : Type} (l : Listing X) (p : X → Bool) :
    l.elems.all p ↔ ∀ x, p x := by
  simp only [List.all_eq_true]
  exact ⟨fun h x => h x (l.covers x),fun h x _ => h x⟩

theorem reach_iff :
    F.reach E x y ↔
      ∀ P : F.V → Prop, P x → (∀ i j, P i → E i j → P j) → P y := by
  classical
  unfold reach
  simp only [all_true,any_true,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · intro h P hx next
    rcases h (fun i => decide (P i)) with (neg|yes)|⟨i,hi,j,e,hj⟩
    · simp [hx] at neg
    · exact of_decide_eq_true yes
    · simp [next i j (of_decide_eq_true hi) e] at hj
  · intro h S
    by_cases sx : S x
    · by_cases sy : S y
      · exact Or.inl (Or.inr sy)
      apply Or.inr
      apply Classical.byContradiction
      intro no
      apply sy
      apply h (fun i => S i) sx
      intro i j hi e
      cases hj : S j
      · exact False.elim (no ⟨i,hi,j,e,by simp [hj]⟩)
      rfl
    · exact Or.inl (Or.inl (by simpa using sx))

theorem pos_iff :
    F.pos E x y ↔ ∃ z, E x z ∧ F.reach E z y := by
  simp only [pos,any_true,Bool.and_eq_true]

theorem edge_iff {r : F.Reply} :
    F.edge r x y ↔ ∃ u, F.legal x u ∧ F.next x u (r x u) = y := by
  simp only [edge,any_true,Bool.and_eq_true,decide_eq_true_eq]

theorem loopEdge_iff {r : F.Reply} {a b : F.V} :
    F.loopEdge r x y a b ↔ F.edge r a b ∧ ∀ i, F.pr i a ≤ F.pr i (F.peak x y i) := by
  simp only [loopEdge,all_true,Bool.and_eq_true,decide_eq_true_eq]

theorem lasso_iff {r : F.Reply} {v : F.V} :
    F.lasso r v x y ↔
      (∀ i, F.pr i (F.peak x y i) % 2 = 0) ∧ F.reach (F.edge r) v x ∧
      F.pos (F.loopEdge r x y) x y ∧ F.pos (F.loopEdge r x y) y x := by
  simp only [lasso,all_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

theorem all_lassos {v : F.V} : F.test v ↔ ∀ r, ∃ x y, F.lasso r v x y := by
  simp only [test,all_true,any_true]

def Segment (E : F.Graph) (x y : F.V) (n : Nat) (w : Nat → F.V) : Prop :=
  w 0 = x ∧ w n = y ∧ ∀ i, i < n → E (w i) (w (i+1))

variable {n m : Nat} {w u : Nat → F.V}

def append (n : Nat) (w u : Nat → F.V) (i : Nat) := if i < n then w i else u (i-n)

theorem at_join (n : Nat) (w u : Nat → F.V) : append n w u n = u 0 := by
  simp [append]

theorem Segment.join (h : Segment E x y n w) (g : Segment E y z m u) :
    Segment E x z (n+m) (append n w u) := by
  refine ⟨?_,?_,?_⟩
  · by_cases hn : n=0
    · subst n
      rw [at_join,g.1,← h.2.1,h.1]
    simp [append,show 0<n by omega,h.1]
  · simp [append,show ¬ n+m<n by omega,g.2.1]
  intro i hi
  by_cases a : i < n
  · rw [append,ite_eq_left a]
    by_cases b : i+1 < n
    · rw [append,ite_eq_left b]
      exact h.2.2 i a
    have e : i+1=n := by omega
    rw [e,at_join,g.1,← h.2.1,← e]
    exact h.2.2 i a
  · rw [append,append,ite_eq_right a,ite_eq_right (by omega),show i+1-n=i-n+1 by omega]
    exact g.2.2 _ (by omega)

theorem single (h : E x y) : Segment E x y 1 (fun i => if i=0 then x else y) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  rw [show i=0 by omega]
  exact h

theorem segment (h : F.reach E x y) : ∃ n w, Segment E x y n w := by
  refine (reach_iff.mp h) (fun y => ∃ n w, Segment E x y n w)
    ⟨0,fun _ => x,rfl,rfl,by intro i hi; omega⟩ ?_
  rintro a b ⟨n,w,hw⟩ e
  exact ⟨_,_,hw.join (single e)⟩

theorem pos_segment (h : F.pos E x y) : ∃ n w, 0 < n ∧ Segment E x y n w := by
  obtain ⟨z,e,hz⟩ := pos_iff.mp h
  obtain ⟨n,w,hw⟩ := segment hz
  exact ⟨_,_,by omega,(single e).join hw⟩

theorem reach_of_run {v : Nat → F.V} {a b : Nat} (h : a ≤ b)
    (step : ∀ i ≥ a, E (v i) (v (i+1))) : F.reach E (v a) (v b) := by
  rw [reach_iff]
  intro P init next
  induction h with
  | refl => exact init
  | step h ih => exact next _ _ ih (step _ h)

theorem pos_of_run {v : Nat → F.V} {a b : Nat} (h : a < b)
    (step : ∀ i ≥ a, E (v i) (v (i+1))) : F.pos E (v a) (v b) :=
  pos_iff.mpr ⟨_,step _ (Nat.le_refl _),reach_of_run (a := a+1) h (fun i hi => step i (by omega))⟩

end Index.Pair.FiniteGame
