import Index.Pair.FReach
import Index.Lineage

/-! Fair paths in a finite graph are witnessed by lassos visiting
both even maxima. The two peaks may coincide, but the closed walk
must have positive length. -/
namespace Index.Pair.FiniteGame
open Round

variable {F : FiniteGame} {E : F.Graph} {x y v : F.V} {r : F.Reply}
variable {n m : Nat} {w u : Nat → F.V}

def FairPath (F : FiniteGame) (r : F.Reply) (v : F.V) :=
  ∃ q : Nat → F.V, q 0 = v ∧ (∀ i, F.edge r (q i) (q (i+1))) ∧ F.game.fair q

private theorem peak_occurs {q : Nat → F.V} (i : Bool)
    (fair : F.game.fair q) :
    ∃ x, F.pr i x % 2 = 0 ∧ Often (fun n => q n = x) ∧
      ∃ n, ∀ j ≥ n, F.pr i (q j) ≤ F.pr i x := by
  obtain ⟨e,he,hf,n,cap⟩ := fair i
  obtain ⟨x,_,occ⟩ := Selection.often_finite (xs := F.vertices.elems)
    (p := fun x j => q j = x ∧ F.pr i x = e) (by
      intro N
      obtain ⟨j,hj,h⟩ := hf N
      exact ⟨j,hj,_,F.vertices.covers _,rfl,h⟩)
  obtain ⟨_,_,_,hx⟩ := occ 0
  rw [← hx] at he cap
  refine ⟨x,he,?_,n,cap⟩
  intro N
  obtain ⟨j,hj,h,_⟩ := occ N
  exact ⟨j,hj,h⟩

theorem lasso_of_path (h : F.FairPath r v) : ∃ x y, F.lasso r v x y := by
  obtain ⟨q,rfl,step,fair⟩ := h
  obtain ⟨x,hx,cx,n,lx⟩ := peak_occurs (F := F) false fair
  obtain ⟨y,hy,cy,m,ly⟩ := peak_occurs (F := F) true fair
  obtain ⟨a,ha,qa⟩ := cx (max n m)
  obtain ⟨b,hb,qb⟩ := cy (a+1)
  obtain ⟨c,hc,qc⟩ := cx (b+1)
  have tail : ∀ i ≥ a, F.loopEdge r x y (q i) (q (i+1)) := by
    intro i hi
    apply loopEdge_iff.mpr
    refine ⟨step i,?_⟩
    intro j
    cases j
    · exact lx i (by omega)
    exact ly i (by omega)
  refine ⟨x,y,lasso_iff.mpr ⟨?_,?_,?_,?_⟩⟩
  · intro j; cases j
    · exact hx
    · exact hy
  · rw [← qa]
    exact reach_of_run (Nat.zero_le _) (fun i _ => step i)
  · have := pos_of_run (a := a) (b := b) (by omega) tail
    rwa [qa,qb] at this
  · have := pos_of_run (v := q) (E := F.loopEdge r x y)
      (a := b) (b := c) (by omega) (fun i hi => tail i (by omega))
    rwa [qb,qc] at this

private theorem cycle_step (h : Segment E x x m u) (pos : 0 < m) (i : Nat) :
    E (u (i % m)) (u ((i+1) % m)) := by
  have lt := Nat.mod_lt i pos
  have e := h.2.2 _ lt
  rw [← Nat.mod_add_mod i]
  by_cases sm : i % m + 1 < m
  · rwa [Nat.mod_eq_of_lt sm]
  have eq : i % m + 1 = m := by omega
  rw [eq,Nat.mod_self,h.1]
  rw [eq,h.2.1] at e
  exact e

def repeatAfter (n m : Nat) (w u : Nat → F.V) (i : Nat) :=
  if i < n then w i else u ((i-n) % m)

private theorem repeat_start (h : Segment E v x n w) (g : u 0 = x) :
    repeatAfter n m w u 0 = v := by
  by_cases hn : n=0
  · subst n
    simp [repeatAfter,g,← h.2.1,h.1]
  simp [repeatAfter,show 0<n by omega,h.1]

private theorem repeat_step (h : Segment (F.edge r) v x n w)
    (g : Segment (F.loopEdge r x y) x x m u) (pos : 0 < m) (i : Nat) :
    F.edge r (repeatAfter n m w u i) (repeatAfter n m w u (i+1)) := by
  by_cases hi : i < n
  · rw [repeatAfter,ite_eq_left hi]
    have e := h.2.2 i hi
    by_cases sm : i+1 < n
    · rw [repeatAfter,ite_eq_left sm]
      exact e
    have eq : i+1=n := by omega
    rw [eq,h.2.1] at e
    simpa [repeatAfter,eq,g.1] using e
  · rw [repeatAfter,repeatAfter,ite_eq_right hi,ite_eq_right (by omega),show i+1-n=i-n+1 by omega]
    exact (loopEdge_iff.mp (cycle_step g pos (i-n))).1

private theorem repeat_fair (g : Segment (F.loopEdge r x y) x x m u)
    (pos : 0 < m) (even : ∀ i, F.pr i (F.peak x y i) % 2 = 0)
    (peaks : ∀ i, ∃ j, j < m ∧ u j = F.peak x y i) :
    F.game.fair (repeatAfter n m w u) := by
  intro i
  obtain ⟨j,hj,ej⟩ := peaks i
  refine ⟨_,even i,?_,n,?_⟩
  · intro N
    have := Nat.le_mul_of_pos_left N pos
    refine ⟨n+(j+m*N),by omega,?_⟩
    change F.pr i (repeatAfter n m w u _) = _
    rw [repeatAfter,ite_eq_right (by omega),Nat.add_sub_cancel_left,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,ej]
  · intro a ha
    change F.pr i (repeatAfter n m w u a) ≤ _
    rw [repeatAfter,ite_eq_right (by omega)]
    exact (loopEdge_iff.mp (g.2.2 _ (Nat.mod_lt (a-n) pos))).2 i

theorem path_of_lasso (h : F.lasso r v x y) : F.FairPath r v := by
  obtain ⟨even,hx,hxy,hyx⟩ := lasso_iff.mp h
  obtain ⟨n,w,hw⟩ := segment hx
  obtain ⟨a,s,ha,hs⟩ := pos_segment hxy
  obtain ⟨b,t,hb,ht⟩ := pos_segment hyx
  have g := hs.join ht
  have pos : 0 < a+b := by omega
  refine ⟨repeatAfter n (a+b) w (append a s t),repeat_start hw g.1,
    repeat_step hw g pos,repeat_fair g pos even ?_⟩
  intro i
  cases i
  · exact ⟨0,pos,g.1⟩
  · exact ⟨a,by omega,(at_join ..).trans ht.1⟩

end Index.Pair.FiniteGame
