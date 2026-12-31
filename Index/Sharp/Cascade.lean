import Index.Sharp.Invariant
import Index.Sharp.Compress
import Index.Sharp.UTail

/-! Correctness of the entire cascade. Infinite emissions project onto
the next engine. Finitely many emissions leave a single growing block. -/
namespace Index.Sharp.Engine
open Round
variable {X : Type} {A : Alg X} {k r h : Nat} {W : Mode A k} {D : Engine A}

theorem reachable {a : D.Top r} (reach : (D.layer (r+1)).Reach W (r+1) h a) :
    ∃ B, D.Rep W h a B := by
  induction reach with
  | init => exact ⟨_,D.initial W r h⟩
  | next _ edge ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨T,rep,_⟩ := hB.next edge
    exact ⟨T,rep⟩

theorem trajectory (a : Nat → D.Top r) (p : Nat → Nat)
    (start : a 0 = (D.layer (r+1)).init)
    (edges : ∀ i, (D.layer (r+1)).Edge W (r+1) h (a i) (a (i+1)) (p i)) :
    ∃ B : Nat → Block A (r+1), B 0 = Block.nil A (r+1) 0 ∧
      (∀ i, D.Rep W h (a i) (B i)) ∧
      (∀ i, D.Change W h (a i) (a (i+1)) (p i) (B i) (B (i+1))) := by
  let V (i : Nat) := {B // D.Rep W h (a i) B}
  have first : D.Rep W h (a 0) (Block.nil A (r+1) 0) := by
    rw [start]
    exact D.initial _ _ _
  have ext (i : Nat) (v : V i) :
      ∃ w : V (i+1), D.Change W h (a i) (a (i+1)) (p i) v.val w.val := by
    obtain ⟨b,hb,link⟩ := v.property.next (edges i)
    exact ⟨⟨b,hb⟩,link⟩
  let path (i : Nat) : V i :=
    Nat.rec (motive := V) ⟨_,first⟩ (fun j v => (ext j v).choose) i
  exact ⟨fun i => (path i).val,rfl,fun i => (path i).property,
    fun i => (ext i (path i)).choose_spec⟩

theorem eventual (p : Nat → Nat) (n b : Nat) (P : A.M) (B : Nat → Block A r)
    (grow : ∀ i, (B i).Prefix (B (i+1)))
    (inc : ∀ i, (B (i+1)).n = (B i).n + 1)
    (init : W.Good 0 ((B 0).cut 0) P b)
    (good : ∀ i, W.Pending (B i) h)
    (sm : ∀ i, p (n+i) ≤ 1)
    (flag : ∀ i, (B (i+1)).Signal P ↔ p (n+i) = 1) :
    W.Outcome p (3 * (b + uniformBound A k h)) := by
  have eq : MaxEven p ↔ ¬ Often (fun i => (B (i+1)).Signal P) := by
    rw [small_tail p n sm]
    simp only [flag]
  cases W with
  | cheap C => exact fun m => eq.mp m (Block.signals (C := C) B P grow inc init good)
  | real R =>
    by_cases occ : Often (fun i => (B (i+1)).Signal P)
    · exact Or.inr ⟨_,by omega,Block.low_of_signals (R := R) (k := k) (h := h)
        (b := b) B P grow inc init good occ⟩
    exact Or.inl (eq.mpr occ)

theorem Correct.layer (lower : D.Correct W r (emitBound A k h)) :
    (D.layer (r+1)).Correct W (r+1) h := by
  constructor
  · intro a ha
    obtain ⟨B,z⟩ := reachable ha
    have low := lower.summarize _ z.lower
    change W.Good 0 a.time (A.mul (D.total a.q.2) a.q.1.1) _
    rw [z.time,z.ctrl,budget]
    exact low.join (B.summary z.pend) (Nat.zero_le _) (B.le (Nat.zero_le _) (Nat.le_refl _))
  intro a p st edges
  obtain ⟨B,b0,rep,link⟩ := trajectory a p st edges
  let l := fun i => D.below (a i) (B i)
  by_cases inf : Often (fun i => 2 ≤ p i)
  · obtain ⟨t,q,zero,steps,eq⟩ := compress (D.Edge W r (emitBound A k h)) l p (by
      intro i
      exact (link i).imp (fun h => ⟨h.1,h.2.1⟩) id) inf
    have start : t 0 = D.init := by
      rw [zero]
      unfold l
      rw [st,b0]
      rfl
    exact (lower.infinite t q start steps).change eq (by rw [budget]; omega)
  obtain ⟨n,after⟩ := not_often inf
  let T (i : Nat) := B (n+i)
  have tail (i : Nat) : l (n+(i+1)) = l (n+i) ∧ p (n+i) ≤ 1 ∧
      (T i).Prefix (T (i+1)) ∧ (T (i+1)).n = (T i).n + 1 ∧
      ((T (i+1)).Signal (D.total (l (n+i)).q) ↔ p (n+i) = 1) := by
    rcases link (n+i) with a|⟨q,_,e⟩
    · exact a
    have := after (n+i) (by omega)
    omega
  have idle (i : Nat) : l (n+i) = l n := by
    induction i with
    | zero => rfl
    | succ i ih => exact (tail i).1.trans ih
  rw [budget]
  refine eventual p n _ (D.total (l n).q) T (fun i => (tail i).2.2.1)
    (fun i => (tail i).2.2.2.1) (lower.summarize _ (rep n).lower)
    (fun i => (rep (n+i)).pend) (fun i => (tail i).2.1) ?_
  intro i
  have sig := (tail i).2.2.2.2
  rw [idle] at sig
  exact sig


theorem cascade_correct (W : Mode A k) (r h : Nat) :
    (cascade A r).Correct W r h := by
  induction r generalizing h with
  | zero =>
    rw [cascade]
    constructor
    · intro a ha
      cases ha with
      | init =>
        cases W with
        | cheap C => exact C.empty 0
        | real R => exact R.empty 0
      | next _ edge =>
        obtain ⟨y,_,_,rank,_⟩ := edge
        exact False.elim (Nat.not_le_of_lt (A.rank_pos y) rank)
    · intro a p st e
      obtain ⟨y,_,_,rank,_⟩ := e 0
      exact False.elim (Nat.not_le_of_lt (A.rank_pos y) rank)
  | succ r ih =>
    rw [cascade]
    exact (ih _).layer

end Index.Sharp.Engine
