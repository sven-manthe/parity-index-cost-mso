import Index.Payment.Fixed

/-! Two states suffice for the payment boards. The second slot
records either a payment or a mark. On a bounded play after the
last mark, there can only be finitely many more payments. -/
namespace Index.Payment.FixedTwo
open Binary

abbrev Letter := Bool → Fixed.Formula Bool

def atoms : Listing (Arc Bool) :=
  ⟨Fixed.atoms.elems.map (fun p => ⟨p.dir,p.dest.1,p.op⟩),by
    rintro ⟨d,s,op⟩
    exact List.mem_map.mpr ⟨⟨d,(s,false),op⟩,Fixed.atoms.covers _,rfl⟩⟩

/-- State false is good and initial. State true is bad. -/
def interpreter : Fixed.Alternating Letter Bool where
  alphabet := Fixed.tabulate (Listing.bool.prod (Fixed.tabulate atoms))
  states := .bool
  init := false
  bad := id
  delta x s := x s

variable {Q M : Type} (G : Board Q)

def bySlot : Board Q := { G with bad := fun _ s => s }

def letter (q : Q) : Letter := fun s => (G.eve q s,G.menu q s)
def tree (a : Address) := letter G (Fixed.vertex G a)

theorem regular_tree (l : Listing Q) : Fixed.Regular (tree G) :=
  ⟨Q,l,G.root,G.child,letter G,fun _ => rfl⟩

/-- Both boards have identical local tables, including the colors
of the successor slots. Hence their four-state encodings coincide. -/
theorem encode_eq :
    Fixed.tree (interpreter.game (tree G)) = Fixed.tree (bySlot G) := by
  funext a
  have eq : Fixed.vertex (interpreter.game (tree G)) a = a := by
    induction a with
    | nil => rfl
    | cons b a ih => exact congrArg (b :: ·) ih
  unfold Fixed.tree
  rw [eq]
  rfl

theorem transfer (init : G.slot = false) (M : Type) (P : Nat) :
    (∃ T : Strategy Q M, Winner (bySlot G) T P) ↔
      ∃ U : Strategy Address M, Winner (interpreter.game (tree G)) U P := by
  have h : Fixed.tag (bySlot G) (bySlot G).root (bySlot G).slot = Fixed.interpreter.init := by
    change (G.slot,G.slot) = (false,false)
    rw [init]
  rw [Fixed.transfer _ h,Fixed.transfer (interpreter.game (tree G)) rfl,encode_eq]

variable {N K : Nat} (h : 0 < N)

private theorem next_charge (s : State N K) (u b : Bool) (q : Nat) :
    let G := board h K
    let e := G.menu s u b
    G.bad (G.child s e.dir) e.dest = false →
      q ≤ action q e.op ∧ (q = action q e.op → e.dest = false) := by
  obtain ⟨i,r⟩ := s
  cases i <;> cases b <;> simp [board,child,action]

private theorem next_good (T : Strategy (State N K) M) (x : Node (State N K) M) (b : Bool) :
    let G := board h K
    let y := play G T x b
    color G y = false → x.charge ≤ y.charge ∧ (x.charge = y.charge → y.slot = false) :=
  next_charge h x.gen x.slot
    (if (board h K).eve x.gen x.slot then T.choose x.addr x.gen x.slot x.mem else b) x.charge


/-- Under any finite peak constraint the two acceptance conditions
agree for every strategy, including unrestricted ones. -/
theorem recolor (T : Strategy (State N K) M) (P : Nat) :
    Winner (board h K) T P ↔ Winner (bySlot (board h K)) T P := by
  constructor
  · intro win r run
    obtain ⟨le,i,quiet⟩ := win r run
    have step (j) (hj : i ≤ j) :
        (r j).charge ≤ (r (j+1)).charge ∧
        ((r j).charge = (r (j+1)).charge → (r (j+1)).slot = false) := by
      obtain ⟨b,e⟩ := run.2 j
      have g := quiet (j+1) (by omega)
      change r (j+1) = play (board h K) T (r j) b at e
      rw [e] at g ⊢
      exact next_good h T (r j) b g
    obtain ⟨d,_,⟨j,hj,hq⟩,minimal⟩ := leastIndex
      (P := fun d => ∃ j ≥ i, P - (r j).charge = d)
      (P - (r i).charge) ⟨i,Nat.le_refl _,rfl⟩
    have stable (k : Nat) (hk : j ≤ k) : (r k).charge = (r j).charge := by
      induction k with
      | zero => rw [show j = 0 by omega]
      | succ k ih =>
        by_cases eq : j = k+1
        · rw [eq]
        have old := ih (by omega)
        have a := (step k (by omega)).1
        have b := le (k+1)
        have c : d ≤ P - (r (k+1)).charge := Nat.le_of_not_gt fun lt =>
          minimal _ lt ⟨k+1,by omega,rfl⟩
        omega
    refine ⟨le,j+1,?_⟩
    rintro (_|k) hk
    · omega
    exact (step k (by omega)).2 ((stable k (by omega)).trans (stable (k+1) (by omega)).symm)
  · intro win r run
    obtain ⟨le,i,quiet⟩ := win r run
    refine ⟨le,i,?_⟩
    intro j hj
    have slot : (r j).slot = false := quiet j hj
    unfold color
    rw [slot]
    cases e : (r j).gen.1 <;> simp [board,e]


theorem board_iff (K : Nat) (M : Type) (P : Nat) :
    (∃ T : Strategy (State N K) M, Winner (board h K) T P) ↔
      ∃ U : Strategy Address M, Winner (interpreter.game (tree (board h K))) U P := by
  rw [← transfer _ rfl]
  exact exists_congr fun T => recolor h T P

/-- A fixed two-state automaton has regular inputs of exact value N
that require N+1 private memory states even at relaxed peak K. -/
theorem sharp (N K : Nat) (pos : 0 < N) (relax : N ≤ K) :
    ∃ t : Address → Letter, Fixed.Regular t ∧
      (∀ P, (∃ (M : Type) (U : Strategy Address M), Winner (interpreter.game t) U P) ↔ N ≤ P) ∧
      (∃ U : Strategy Address (Fin (N+1)), Winner (interpreter.game t) U N) ∧
      (∀ (M : Type) (U : Strategy Address M) (code : M → Fin N), Function.Injective code →
        ¬ Winner (interpreter.game t) U K) := by
  refine ⟨_,regular_tree (board pos K) (regular N K),?_,?_,?_⟩
  · intro P
    simp only [← board_iff]
    exact optimal_peak pos relax P
  · exact (board_iff pos K _ _).mp ⟨_,(winner_iff ..).mpr (upper pos K)⟩
  · intro M U code inj win
    obtain ⟨T,w⟩ := (board_iff pos K M K).mpr ⟨U,win⟩
    exact Binary.lower pos T code inj ((winner_iff ..).mp w)

/-- Failure at the exact value, for any correction and memory budget. -/
theorem no_tradeoff (m : Nat) (α : Nat → Nat) :
    ∃ (t : Address → Letter) (v : Nat), Fixed.Regular t ∧
      (∀ P, (∃ (M : Type) (U : Strategy Address M), Winner (interpreter.game t) U P) ↔ v ≤ P) ∧
      (∀ (M : Type) (U : Strategy Address M) (code : M → Fin m), Function.Injective code →
        ¬ Winner (interpreter.game t) U (α v)) := by
  let v := m+1
  obtain ⟨t,r,exactPeak,_,loss⟩ := sharp v (max v (α v)) (by omega) (Nat.le_max_left ..)
  refine ⟨t,v,r,exactPeak,?_⟩
  intro M U code inj win
  exact loss M U (fun x => (code x).castSucc)
    (fun _ _ e => inj (Fin.ext (congrArg (@Fin.val v) e)))
    (win.weaken (Nat.le_max_right ..))

end Index.Payment.FixedTwo
