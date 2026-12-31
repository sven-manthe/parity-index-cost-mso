import Index.Assembly
import Index.Consistency
import Index.Greedy

/-! A decorated branch after a finite search. The first marked
position consumes its offer on the current letter. A successful stop
makes no further counter check. Directions refer to actual replies. -/
namespace Index.Factor.Word
open HitGame.Section Odd
variable {G : Game} {m h : Nat}

abbrev Row (G : Game) (m : Nat) :=
  Fin G.states → Fin m → Offer G → Option (Reply G × Fin m)

structure Symbol (G : Game) (m : Nat) where
  letter : Fin G.letters
  marked : Fin G.states → Bool
  row : Row G m
  dir : Bool

structure Frame (G : Game) (m : Nat) where
  q : Fin G.states
  mem : Fin m
  offer : Offer G

abbrev Input (G : Game) (m : Nat) := Nat → Symbol G m
abbrev Guess (G : Game) (m : Nat) := Nat → Frame G m

def emits (s : Symbol G m) (x : Frame G m) : Nat × Nat :=
  ((G.source s.letter x.q x.offer.1).val,G.lo+x.offer.2.val)

def step (s : Symbol G m) (x y : Frame G m) (r : Reply G) :=
  G.enabled s.letter x.q x.offer.1 ∧ G.listed s.letter x.q x.offer.1 r ∧
  G.dest s.letter x.q x.offer.1 r = (s.dir,y.q) ∧
  s.row x.q x.mem x.offer = some (r,y.mem)

def stop (s : Symbol G m) (x : Frame G m) :=
  G.enabled s.letter x.q x.offer.1 ∧ ¬∃ r, G.listed s.letter x.q x.offer.1 r = true

/-- The simultaneous counter test on emitted pairs. Counters start at
zero at the origin and count each newly completed pair of maxima. -/
def low (G : Game) (h : Nat) (pairs : List (Nat × Nat)) :=
  ∀ p : Fin G.colors, ∀ e : Fin (G.width+1),
    p.val % 2 = 1 → (G.lo+e.val) % 2 = 0 →
    ∀ u v, pairs = u ++ v →
      (u.foldl (fun c z => Greedy.update p.val (G.lo+e.val) c z.1 z.2) Greedy.reset).count ≤ h

theorem low_iff {t : Tree G} {w : History G} {pairs : List (Nat × Nat)}
    (eq : w.map (colors t) = pairs) : low G h pairs ↔ Safe t h w := by
  subst pairs
  rw [Greedy.safe_iff]
  constructor
  · intro test p e odd even u v cut
    have := test p e odd even _ _ (by rw [cut,List.map_append])
    rw [List.foldl_map] at this
    exact this
  · intro safe p e odd even u v cut
    obtain ⟨l,r,split,rfl,rfl⟩ := List.map_eq_append_iff.mp cut
    rw [List.foldl_map]
    exact safe p e odd even l r split

def good (f : Nat → Nat × Nat) :=
  ∃ e, e%2 = 0 ∧ (∀ n, ∃ i ≥ n, (f i).2 = e) ∧ ∃ n, ∀ i ≥ n, (f i).2 ≤ e

def Accepts (s : Input G m) (i : Fin m) (h : Nat) :=
  ∃ x : Guess G m, (s 0).marked (x 0).q ∧ (x 0).mem = i ∧
    let f := fun j => emits (s j) (x j)
    (∃ n, stop (s n) (x n) ∧
      (∀ j < n, ∃ r, step (s j) (x j) (x (j+1)) r) ∧ low G h (pref f n)) ∨
    ((∀ j, ∃ r, step (s j) (x j) (x (j+1)) r) ∧
      (∀ n, low G h (pref f n)) ∧ good f)

/-- A finite search prefix, then the successive outgoing directions.
Every prefix address is possible, including the root. -/
structure Branch where
  addr : Nat → Addr
  dir : Nat → Bool
  next : ∀ i, addr (i+1) = addr i ++ [dir i]

open Classical in
noncomputable def mask (P : Prop) : Bool := decide P

@[simp] theorem mask_true {P : Prop} : mask P = true ↔ P := by simp [mask]

noncomputable def read (t : Tree G) (R : Pos G → Prop) (T : Table G m) (β : Branch) : Input G m :=
  fun i => ⟨t (β.addr i),fun q => mask (R (β.addr i,q)),fun q => T (β.addr i,q),β.dir i⟩

def atNode (β : Branch) (x : Guess G m) (i : Nat) : Pos G := (β.addr i,(x i).q)

variable {t : Tree G} {R : Pos G → Prop} {T : Table G m} {β : Branch} {x : Guess G m}
    {i : Fin m} {n : Nat} {r : Reply G}

theorem edge (st : step (read t R T β n) (x n) (x (n+1)) r) :
    Run.Edge t T (atNode β x n,(x n).offer,r) (x n).mem (atNode β x (n+1)) (x (n+1)).mem := by
  refine ⟨st.1,st.2.1,?_,st.2.2.2⟩
  have eq : G.dest (t (β.addr n)) (x n).q (x n).offer.1 r = (β.dir n,(x (n+1)).q) := st.2.2.1
  simp only [nextPos,atNode,eq,β.next]

theorem realize (steps : ∀ j < n, ∃ r, step (read t R T β j) (x j) (x (j+1)) r) :
    ∃ w, follows t T (atNode β x 0) (x 0).mem w (atNode β x n) (x n).mem ∧
      w.map (colors t) = pref (fun j => emits (read t R T β j) (x j)) n := by
  induction n with
  | zero => exact ⟨[],.start,rfl⟩
  | succ n ih =>
    obtain ⟨w,path,eq⟩ := ih (fun j hj => steps j (by omega))
    obtain ⟨r,st⟩ := steps n (by omega)
    exact ⟨_,(edge st).extend path,by rw [List.map_append,eq,pref_succ]; rfl⟩

def Cheap (t : Tree G) (R : Pos G → Prop) (T : Table G m) (i : Fin m) (h : Nat) :=
  ∃ β : Branch, Accepts (read t R T β) i h

theorem sound (cheap : Cheap t R T i h)
    (bad : ∀ p, R p → Spoils t T i p h) : False := by
  obtain ⟨β,x,mark,rfl,fin|inf⟩ := cheap
  · obtain ⟨n,endAt,steps,lowCost⟩ := fin
    obtain ⟨w,path,eq⟩ := realize steps
    apply endAt.2
    exact (bad (atNode β x 0) (mask_true.mp mark)).1 _ _ _ path ((low_iff eq).mp lowCost) (x n).offer endAt.1
  · obtain ⟨steps,cost,par⟩ := inf
    let π : Nat → Step G := fun j => (atNode β x j,(x j).offer,Classical.choose (steps j))
    have stream : Run.Edges t T π (fun j => (x j).mem) :=
      fun j => edge (Classical.choose_spec (steps j))
    apply (bad (atNode β x 0) (mask_true.mp mark)).2 π stream.infinite _ par
    intro n
    apply (low_iff (pairs := pref (fun j => emits (read t R T β j) (x j)) n) ?_).mp (cost n)
    rw [List.map_map]
    rfl

def direction (t : Tree G) (z : Step G) := (G.dest (t z.1.1) z.1.2 z.2.1.1 z.2.2).1

def branch (a : Addr) (δ : Nat → Bool) : Branch :=
  ⟨Nat.rec (motive := fun _ => Addr) a (fun i s => s ++ [δ i]),δ,fun _ => rfl⟩

private theorem next_addr {z : Step G} {q : Pos G} {j : Fin m}
    (e : Run.Edge t T z i q j) : q.1 = z.1.1 ++ [direction t z] := by
  rw [← e.dest]; rfl

private theorem project {z : Step G} {p : Pos G}
    (here : z.1 = atNode β x n) (offer : z.2.1 = (x n).offer)
    (there : p = atNode β x (n+1)) (dir : β.dir n = direction t z)
    (e : Run.Edge t T z (x n).mem p (x (n+1)).mem) :
    step (read t R T β n) (x n) (x (n+1)) z.2.2 := by
  obtain ⟨en,ls,dest,ans⟩ := e
  have move := congrArg Prod.snd dest
  unfold direction at dir
  rw [here,offer] at en ls ans dir
  simp only [nextPos,there,here,offer] at move
  exact ⟨en,ls,Prod.ext dir.symm move,ans⟩

theorem finite {p q : Pos G} {w : History G} {j : Fin m} {a : Offer G}
    (mark : R p) (path : follows t T p i w q j) (safe : Safe t h w)
    (en : enabled t q a) (blocked : ¬∃ r, listed t q a r) : Cheap t R T i h := by
  obtain ⟨pos,μ,start,init,finish,_,edges⟩ := Run.finite_iff.mp path
  let β := branch p.1 (fun n => if hl : n < w.length then direction t w[n] else false)
  let x : Guess G m := fun n =>
    ⟨(pos n).2,μ n,if hl : n < w.length then w[n].2.1 else a⟩
  have here (n : Nat) (hn : n ≤ w.length) : pos n = atNode β x n := by
    refine Prod.ext ?_ rfl
    change (pos n).1 = β.addr n
    induction n with
    | zero => rw [start]; rfl
    | succ n ih =>
      obtain ⟨eq,e⟩ := edges n hn
      rw [β.next,next_addr e,eq,ih (by omega)]
      simp [β,branch,show n < w.length from hn]
  have atZero : atNode β x 0 = p := (here 0 (Nat.zero_le _)).symm.trans start
  have atEnd : atNode β x w.length = q := (here _ (Nat.le_refl _)).symm.trans finish
  have label (n : Nat) (hn : n < w.length) : w[n].2.1 = (x n).offer := by simp [x,hn]
  refine ⟨β,x,mask_true.mpr (show R (atNode β x 0) by rwa [atZero]),init,.inl ⟨w.length,?_,?_,?_⟩⟩
  · have term : (x w.length).offer = a := by simp [x]
    change enabled t (atNode β x w.length) (x w.length).offer ∧
      ¬∃ r, listed t (atNode β x w.length) (x w.length).offer r
    rw [atEnd,term]
    exact ⟨en,blocked⟩
  · intro n hn
    obtain ⟨eq,e⟩ := edges n hn
    exact ⟨_,project (eq.trans (here n (by omega))) (label n hn) (here _ hn)
      (by simp [β,branch,hn]) e⟩
  · apply (low_iff (t := t) (w := w) ?_).mpr safe
    apply List.ext_getElem (by simp [pref])
    intro n hn _
    simp only [List.length_map] at hn
    simp only [pref,List.getElem_map,List.getElem_range]
    unfold colors source target
    rw [(edges n hn).1,here _ (by omega),label n hn]
    rfl

theorem infinite {p : Pos G} {π : Nat → Step G} (mark : R p)
    (path : Infinite (follows t T p i) π)
    (safe : ∀ n, Safe t h (pref π n)) (par : Parity π) : Cheap t R T i h := by
  obtain ⟨μ,rfl,rfl,edges⟩ := Run.infinite_iff.mp path
  let β : Branch := ⟨fun n => (π n).1.1,fun n => direction t (π n),fun n => next_addr (edges n)⟩
  let x : Guess G m := fun n => ⟨(π n).1.2,μ n,(π n).2.1⟩
  refine ⟨β,x,mask_true.mpr mark,rfl,.inr ⟨fun n => ⟨(π n).2.2,?_⟩,fun n => (low_iff ?_).mpr (safe n),par⟩⟩
  · exact project (z := π n) (p := (π (n+1)).1) rfl rfl rfl rfl (edges n)
  · rw [List.map_map]; rfl

/-- This equivalence includes empty markings and stops with no pair. -/
theorem cheap_iff : Cheap t R T i h ↔ ¬∀ p, R p → Spoils t T i p h := by
  refine ⟨sound,fun no => ?_⟩
  apply Classical.byContradiction
  intro expensive
  apply no
  intro p mark
  constructor
  · intro w q j path safe a en
    exact Classical.byContradiction (fun blocked => expensive (finite mark path safe en blocked))
  · intro π inf safe par
    exact expensive (infinite mark inf safe par)

end Index.Factor.Word
