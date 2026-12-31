import Index.Payment.Transfer

/-! Equivalence of the block presentation with edge-by-edge plays. -/
namespace Index.Payment.Binary
variable {Q M S I : Type} (G : Arena Q S I) (T : Policy Q M S I)

def Run (r : Nat → Position Q M S) :=
  r 0 = start G T ∧ ∀ i, ∃ b, r (i+1) = play G T (r i) b

def Winner (P : Nat) :=
  ∀ r, Run G T r → (∀ i, (r i).charge ≤ P) ∧ ∃ i, ∀ j ≥ i, color G (r j) = false

variable {G T} {x y : Position Q M S} {m : Bool}
theorem Walk.realize [Inhabited I] (w : Walk G T x y m) :
    ∃ (r : Nat → Position Q M S) (n : Nat), r 0 = x ∧ r n = y ∧
      ∀ i, ∃ b, r (i+1) = play G T (r i) b := by
  induction w with
  | nil =>
    exact ⟨Nat.rec x (fun _ z => play G T z default),0,rfl,rfl,fun _ => ⟨default,rfl⟩⟩
  | snoc _ b ih =>
    obtain ⟨r,n,hd,last,edges⟩ := ih
    let s (i : Nat) := Nat.rec (motive := fun _ => Position Q M S) (r 0)
      (fun j z => if j < n then r (j+1) else play G T z b) i
    have eq (i) (hi : i ≤ n) : s i = r i := by
      cases i with
      | zero => rfl
      | succ j => simp [s,show j < n by omega]
    refine ⟨s,n+1,hd,?_,?_⟩
    · change (if n < n then _ else play G T (s n) b) = _
      simp [eq n (Nat.le_refl _),last]
    intro i
    by_cases h : i < n
    · rw [eq (i+1) h,eq i (Nat.le_of_lt h)]
      exact edges i
    · refine ⟨b,?_⟩
      change (if i < n then _ else play G T (s i) b) = _
      simp [h]

theorem Walk.uncons (w : Walk G T x y m) :
    (x = y ∧ m = false) ∨ ∃ b n, Walk G T (play G T x b) y n ∧
      m = (color G (play G T x b) || n) := by
  induction w with
  | nil => exact .inl ⟨rfl,rfl⟩
  | snoc _ d ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨b,n,p,rfl⟩
    · exact ⟨d,false,.nil _,by simp⟩
    · exact ⟨b,_,p.snoc d,Bool.or_assoc ..⟩

theorem Walk.length (w : Walk G T x y m) : x.addr.length ≤ y.addr.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le.step ih

private def Tail (G : Arena Q S I) (T : Policy Q M S I) (x : Position Q M S) :=
  ∃ r : Nat → Position Q M S, r 0 = x ∧ ∀ i, Walk G T (r i) (r (i+1)) true

private structure Plan (G : Arena Q S I) (T : Policy Q M S I) where
  now : Position Q M S
  goal : Position Q M S
  walk : Walk G T now goal true
  tail : Tail G T goal

private def Plan.left (p : Plan G T) := p.goal.addr.length - p.now.addr.length

private theorem plan {b} (w : Walk G T x y b) (t : Tail G T y) :
    ∃ p : Plan G T, p.now = x := by
  obtain ⟨r,rfl,steps⟩ := t
  have a : Walk G T x (r 1) true := by simpa using w.append (steps 0)
  exact ⟨⟨_,_,a,fun i => r (i+1),rfl,fun i => steps (i+1)⟩,rfl⟩

private theorem advance (p : Plan G T) :
    ∃ q : Plan G T, (∃ b, q.now = play G T p.now b) ∧
      (color G q.now = false → q.left < p.left) := by
  rcases p.walk.uncons with ⟨_,bad⟩|⟨b,m,w,e⟩
  · contradiction
  cases h : color G (play G T p.now b)
  · rw [h,Bool.false_or] at e
    subst m
    refine ⟨⟨_,_,w,p.tail⟩,⟨b,rfl⟩,fun _ => ?_⟩
    have le : p.now.addr.length + 1 ≤ p.goal.addr.length := w.length
    change p.goal.addr.length - (p.now.addr.length+1) < p.goal.addr.length - p.now.addr.length
    omega
  · obtain ⟨q,hq⟩ := plan w p.tail
    exact ⟨q,⟨b,hq⟩,by simp [hq,h]⟩


theorem winner_iff [Inhabited I] (G : Arena Q S I) (T : Policy Q M S I) (P : Nat) :
    Winner G T P ↔ Wins G T P := by
  classical
  constructor
  · intro win
    constructor
    · rintro x ⟨_,w⟩
      obtain ⟨r,n,h,e,a⟩ := w.realize
      exact e ▸ (win r ⟨h,a⟩).1 n
    rintro ⟨r,⟨_,w⟩,s⟩
    obtain ⟨p,hp⟩ := plan w ⟨r,rfl,s⟩
    obtain ⟨f,init,edges⟩ := chain (X := fun _ => Plan G T) p
      (R := fun _ x y => (∃ b, y.now = play G T x.now b) ∧
        (color G y.now = false → y.left < x.left)) (fun _ => advance)
    obtain ⟨i,hi⟩ := (win (fun n => (f n).now) ⟨by simp only [init,hp],fun n => (edges n).1⟩).2
    have le (k : Nat) : (f (i+k)).left + k ≤ (f i).left := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := (edges (i+k)).2 (hi (i+k+1) (by omega))
        rw [← Nat.add_assoc i k 1]
        omega
    have := le ((f i).left+1)
    omega
  · rintro ⟨peak,finite⟩ r ⟨root,moves⟩
    have segment (i k : Nat) : ∃ m, Walk G T (r i) (r (i+k)) m := by
      induction k with
      | zero => exact ⟨_,.nil _⟩
      | succ k ih =>
        obtain ⟨_,w⟩ := ih
        obtain ⟨b,h⟩ := moves (i+k)
        rw [← Nat.add_assoc,h]
        exact ⟨_,w.snoc b⟩
    constructor
    · intro i
      apply peak
      simpa only [root,Nat.zero_add,Reached] using segment 0 i
    apply Classical.byContradiction
    intro no
    apply finite
    have step (i : Nat) : ∃ j, Walk G T (r i) (r j) true := by
      have late : ∃ j, i+1 ≤ j ∧ color G (r j) = true := by
        apply Classical.byContradiction
        intro absent
        exact no ⟨i+1,fun j hj => Bool.eq_false_iff.mpr (fun bad => absent ⟨j,hj,bad⟩)⟩
      obtain ⟨j,hj,c⟩ := late
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_right_comm] at c
      obtain ⟨b,h⟩ := moves (i+k)
      obtain ⟨_,w⟩ := segment i k
      rw [h] at c
      exact ⟨i+k+1,by rw [h]; simpa [c] using w.snoc b⟩
    obtain ⟨f,a,p⟩ := chain (X := fun _ => Nat) 0
      (R := fun _ i j => Walk G T (r i) (r j) true) (fun _ => step)
    exact ⟨fun i => r (f i),by simp only [a,root]; exact ⟨_,.nil _⟩,p⟩

/-- Theorem 3, with ordinary infinite plays and the charge at every step. -/
theorem memory_on_trees (N K : Nat) (pos : 0 < N) :
    ∃ (Q : Type) (_ : Listing Q) (G : Board Q),
      (∃ S : Strategy Q (Fin (N+1)), Winner G S N) ∧
      ∀ (M : Type) (T : Strategy Q M) (code : M → Fin N), Function.Injective code →
        ¬ Winner G T K := by
  obtain ⟨Q,L,G,⟨S,win⟩,lower⟩ := binary_tradeoff N K pos
  exact ⟨Q,L,G,⟨S,(winner_iff ..).mpr win⟩,fun M T code inj w =>
    lower M T code inj ((winner_iff ..).mp w)⟩

/-- Menu entries with the same endpoint give exactly the same edge.
Neither the successor position nor the memory update depends on their indices. -/
def Simple (B : Board Q) : Prop :=
  ∀ q s i j, (B.menu q s i).dir = (B.menu q s j).dir →
    (B.menu q s i).dest = (B.menu q s j).dest → B.menu q s i = B.menu q s j

theorem board_simple {N : Nat} (h : 0 < N) (K : Nat) : Simple (board h K) := by
  rintro ⟨stage,reg⟩ s i j
  cases stage <;> simp [board] <;> grind

theorem simple_memory_on_trees (N K : Nat) (pos : 0 < N) :
    ∃ (Q : Type) (_ : Listing Q) (G : Board Q), Simple G ∧
      (∃ S : Strategy Q (Fin (N+1)), Winner G S N) ∧
      ∀ (M : Type) (T : Strategy Q M) (code : M → Fin N), Function.Injective code →
        ¬ Winner G T K := by
  refine ⟨_,regular N K,board pos K,board_simple pos K,⟨_,(winner_iff ..).mpr (upper pos K)⟩,?_⟩
  intro M T code inj win
  exact lower pos T code inj ((winner_iff ..).mp win)

end Index.Payment.Binary
