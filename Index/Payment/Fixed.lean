import Index.Payment.Charge

/-! A single alternating one-counter automaton with state colors.

Its input alphabet consists of local tables. The destination of each
atom carries its own bad bit, computed by the input generator from
the child state. As that bit is already a function of the destination
vertex of the original arena, the two strategies use equal memory. -/
namespace Index.Payment.Fixed
open Binary

/-- A disjunction (true) or conjunction (false) of two atoms.
Each atom gives a direction, a successor state and an action of the
single counter. A repeated atom gives a forced transition. -/
abbrev Formula (S : Type) := Bool × (Bool → Arc S)

structure Alternating (L S : Type) where
  alphabet : Listing L
  states : Listing S
  init : S
  bad : S → Bool
  delta : L → S → Formula S

variable {L S M Q : Type}

/-- Newest direction first, as in the definition of the arena.
The tree generator uses only directions, with no private inputs. -/
def Regular (t : Address → L) :=
  ∃ (V : Type) (_ : Listing V) (root : V) (child : V → Bool → V) (label : V → L),
    ∀ a, t a = label (a.foldr (fun b v => child v b) root)

/-- Flat formula semantics. The owner chooses one atom and follows
it to a child. The only possible change to the charge is the action
on that atom. The private memory can be updated on the whole edge. -/
def Alternating.game (A : Alternating L S) (t : Address → L) : Arena Address S Bool where
  slot := A.init
  root := []
  child a d := d::a
  eve a s := (A.delta (t a) s).1
  bad _ s := A.bad s
  menu a s := (A.delta (t a) s).2

abbrev Tagged := Bool × Bool
abbrev Letter := Bool → Formula Tagged

def tabulate (E : Listing S) : Listing (Bool → S) :=
  ⟨(E.prod E).elems.map (fun p b => if b then p.2 else p.1),by
    intro f
    refine List.mem_map.mpr ⟨(f false,f true),Listing.covers _ _,?_⟩
    funext b
    cases b <;> rfl⟩

def tags : Listing Tagged := Listing.bool.prod .bool

def atoms : Listing (Arc Tagged) :=
  let ops : Listing Action := ⟨[.skip,.inc,.reset],by intro op; cases op <;> simp⟩
  let code := Listing.bool.prod (tags.prod ops)
  ⟨code.elems.map (fun p => ⟨p.1,p.2.1,p.2.2⟩),by
    rintro ⟨b,t,op⟩
    exact List.mem_map.mpr ⟨(b,t,op),code.covers _,rfl⟩⟩

/-- The state consists of a slot and its color. The formula only
consults the slot. Neither finite listing depends on the arena. -/
def interpreter : Alternating Letter Tagged where
  alphabet := tabulate (Listing.bool.prod (tabulate atoms))
  states := tags
  init := (false,false)
  bad s := s.2
  delta x s := x s.1

abbrev Control (M : Type) := Policy Address M Tagged Bool

variable (G : Board Q)

def tag (q : Q) (s : Bool) : Tagged := (s,G.bad q s)

def atom (q : Q) (e : Arc Bool) : Arc Tagged :=
  ⟨e.dir,tag G (G.child q e.dir) e.dest,e.op⟩

def label (q : Q) : Letter :=
  fun s => (G.eve q s,fun i => atom G q (G.menu q s i))

def vertex (a : Address) := a.foldr (fun b q => G.child q b) G.root
def tree (a : Address) := label G (vertex G a)

theorem regular_tree (l : Listing Q) : Regular (tree G) :=
  ⟨Q,l,G.root,G.child,label G,fun _ => rfl⟩

def lift (T : Strategy Q M) : Control M where
  init := T.init
  choose a _ s m := T.choose a (vertex G a) s.1 m
  update a _ s m e := T.update a (vertex G a) s.1 m ⟨e.dir,e.dest.1,e.op⟩

def lower (U : Control M) : Strategy Q M where
  init := U.init
  choose a q s m := U.choose a a (tag G q s) m
  update a q s m e := U.update a a (tag G q s) m (atom G q e)

/-- The state and memory at a translated position are uniquely fixed
by the current original position, without consulting the play prefix. -/
def image (x : Node Q M) : Position Address M Tagged :=
  ⟨x.addr,x.addr,tag G x.gen x.slot,x.mem,x.charge⟩

structure Matches (T : Strategy Q M) (U : Control M) : Prop where
  init : T.init = U.init
  choice : ∀ a s m, T.choose a (vertex G a) s m =
    U.choose a a (tag G (vertex G a) s) m
  edge : ∀ a s m e, T.update a (vertex G a) s m e =
    U.update a a (tag G (vertex G a) s) m (atom G (vertex G a) e)

theorem lift_matches (T : Strategy Q M) : Matches G T (lift G T) :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem lower_matches (U : Control M) : Matches G (lower G U) U :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩

variable {G} {T : Strategy Q M} {U : Control M}

theorem Matches.start_eq (f : Matches G T U) (init : tag G G.root G.slot = interpreter.init) :
    image G (start G T) = start (interpreter.game (tree G)) U := by
  change Position.mk [] [] (tag G G.root G.slot) T.init 0 =
    Position.mk [] [] interpreter.init U.init 0
  rw [init,f.init]

theorem Matches.step (f : Matches G T U) {x : Node Q M} (h : Reached G T x) (b : Bool) :
    image G (play G T x b) = play (interpreter.game (tree G)) U (image G x) b := by
  have eq : x.gen = vertex G x.addr := h.public
  simp only [image,play,Alternating.game,interpreter,tree,label,eq,f.choice,f.edge]
  rfl

theorem reached_at {r : Nat → Node Q M} (h : Run G T r) (i : Nat) :
    Reached G T (r i) := by
  induction i with
  | zero => rw [h.1]; exact ⟨_,.nil _⟩
  | succ i ih =>
    obtain ⟨b,e⟩ := h.2 i
    rw [e]
    exact ih.extend ((Walk.nil _).snoc b)

/-- Project any infinite run by following exactly its choices. -/
theorem Matches.project (f : Matches G T U) (init : tag G G.root G.slot = interpreter.init)
    (r : Nat → Position Address M Tagged) (run : Run (interpreter.game (tree G)) U r) :
    ∃ s, Run G T s ∧ r = fun i => image G (s i) := by
  let b := fun i => Classical.choose (run.2 i)
  let s : Nat → Node Q M := fun i => Nat.rec (motive := fun _ => Node Q M) (start G T) (fun j x => play G T x (b j)) i
  have moves : Run G T s := ⟨rfl,fun i => ⟨b i,rfl⟩⟩
  refine ⟨s,moves,?_⟩
  funext i
  change r i = image G (s i)
  induction i with
  | zero => exact run.1.trans (f.start_eq init).symm
  | succ i ih =>
    have step : r (i+1) = play (interpreter.game (tree G)) U (r i) (b i) :=
      Classical.choose_spec (run.2 i)
    rw [step,ih,← f.step (reached_at moves i)]

theorem Matches.winner_iff (f : Matches G T U) (init : tag G G.root G.slot = interpreter.init)
    (P : Nat) : Winner G T P ↔ Winner (interpreter.game (tree G)) U P := by
  constructor
  · intro win r run
    obtain ⟨s,h,rfl⟩ := f.project init r run
    exact win s h
  · intro win r run
    apply win (fun i => image G (r i))
    constructor
    · exact (congrArg (image G) run.1).trans (f.start_eq init)
    intro i
    obtain ⟨b,e⟩ := run.2 i
    exact ⟨b,(congrArg (image G) e).trans (f.step (reached_at run i) b)⟩

/-- All peaks and memory types are preserved simultaneously. -/
theorem transfer (G : Board Q) (init : tag G G.root G.slot = interpreter.init)
    (M : Type) (P : Nat) :
    (∃ T : Strategy Q M, Winner G T P) ↔
      ∃ U : Control M, Winner (interpreter.game (tree G)) U P :=
  ⟨fun ⟨T,w⟩ => ⟨_,((lift_matches G T).winner_iff init P).mp w⟩,
   fun ⟨U,w⟩ => ⟨_,((lower_matches G U).winner_iff init P).mpr w⟩⟩


/-- Exact peak and memory bounds for regular inputs of one fixed
four-state automaton. Even at peak K, every controller with at most
N memory states loses, while N+1 suffice at peak N. -/
theorem sharp (N K : Nat) (pos : 0 < N) (relax : N ≤ K) :
    ∃ t : Address → Letter, Regular t ∧
      (∀ P, (∃ (M : Type) (U : Control M), Winner (interpreter.game t) U P) ↔ N ≤ P) ∧
      (∃ U : Control (Fin (N+1)), Winner (interpreter.game t) U N) ∧
      (∀ (M : Type) (U : Control M) (code : M → Fin N), Function.Injective code →
        ¬ Winner (interpreter.game t) U K) := by
  let G := board pos K
  have init : tag G G.root G.slot = interpreter.init := rfl
  refine ⟨tree G,regular_tree G (regular N K),?_,?_,?_⟩
  · intro P
    simp only [← transfer G init]
    exact optimal_peak pos relax P
  · exact (transfer G init _ _).mp ⟨_,(winner_iff ..).mpr (upper pos K)⟩
  · intro M U code inj win
    obtain ⟨T,w⟩ := (transfer G init M K).mpr ⟨U,win⟩
    exact Binary.lower pos T code inj ((winner_iff ..).mp w)

/-- No memory bound m and no correction α of the exact value suffice
for the boundedness player even on the regular inputs of interpreter. -/
theorem no_tradeoff (m : Nat) (α : Nat → Nat) :
    ∃ (t : Address → Letter) (v : Nat), Regular t ∧
      (∀ P, (∃ (M : Type) (U : Control M), Winner (interpreter.game t) U P) ↔ v ≤ P) ∧
      (∀ (M : Type) (U : Control M) (code : M → Fin m), Function.Injective code →
        ¬ Winner (interpreter.game t) U (α v)) := by
  let v := m+1
  obtain ⟨t,r,exactPeak,_,loss⟩ := sharp v (max v (α v)) (by omega) (Nat.le_max_left ..)
  refine ⟨t,v,r,exactPeak,?_⟩
  intro M U code inj win
  exact loss M U (fun x => (code x).castSucc)
    (fun _ _ e => inj (Fin.ext (congrArg (@Fin.val v) e)))
    (win.weaken (Nat.le_max_right ..))

end Index.Payment.Fixed
