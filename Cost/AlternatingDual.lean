import Cost.AlternatingS

/-! Exact threshold duality. A B move supplies a listed reply for
each enabled S move. At an increment it may abandon the corresponding
counter until the next reset. Only a check on an active counter can
be claimed as a successful exit. Thus long unchecked stretches of
increments are harmless. The construction is independent of the cap. -/
namespace Cost.AlternatingS
open Index Index.Factor Index.Round
variable {l : Nat} (A : AlternatingS l)

abbrev Mask := A.C → Bool
abbrev Choice := (A.U → A.D) × A.Mask

def statesB := A.states.prod (Listing.arr A.digits Listing.bool)
def movesB := (Listing.arr (A.actions+1) A.replies).prod (Listing.arr A.digits Listing.bool)

def pack (q : A.Q) (z : A.Mask) : A.statesB.Id :=
  letI := A.stateEq
  letI : DecidableEq A.Mask := (Listing.fin _).decFunc
  A.statesB.code (q,z)

@[simp] theorem unpack (q : A.Q) (z : A.Mask) : A.statesB.read (A.pack q z) = (q,z) := by
  letI := A.stateEq
  letI : DecidableEq A.Mask := (Listing.fin _).decFunc
  unfold pack
  exact Listing.read_code _ _

def active (op : SOp) (z keep : Bool) : Bool :=
  match op with
  | .hold => z
  | .increment => z && keep
  | .clear | .checkReset => true

def charge (op : SOp) (z keep : Bool) : BOp :=
  match op with
  | .hold => .hold
  | .increment => if z && keep then .incrementCheck else .clear
  | .clear | .checkReset => .clear

private theorem charge_spec (o : SOp) (z keep : Bool) (x : Nat) :
    (charge o z keep).apply (if z then x else 0) =
      if active o z keep then Sharp.advance o x else 0 := by
  cases o <;> cases z <;> cases keep <;> rfl

def allowed (x : Fin l) (q : A.Q) (r : A.U → A.D) :=
  (List.finRange (A.actions+1)).all fun a => !A.enabled x q a || A.offered x q a (r a)

def cont (x : Fin l) (q : A.Q) (z : A.Mask) (a : A.U) (d : A.D) :=
  A.enabled x q a && (List.finRange A.digits).all fun c =>
    !z c || decide (A.ops x q a d c ≠ .checkReset)

def dualGame : Multi.Game l where
  states := A.statesB.elems.length
  actions := A.movesB.elems.length
  replies := A.actions
  digits := A.digits
  pairs := A.bound
  enabled x s u := A.allowed x (A.statesB.read s).1 (A.movesB.read u).1
  offered x s u a :=
    let p := A.statesB.read s
    A.cont x p.1 p.2 a ((A.movesB.read u).1 a)
  dir x s u a := A.dir x (A.statesB.read s).1 a ((A.movesB.read u).1 a)
  target x s u a :=
    let p := A.statesB.read s
    let r := A.movesB.read u
    A.pack (A.target x p.1 a (r.1 a))
      (fun c => active (A.ops x p.1 a (r.1 a) c) (p.2 c) (r.2 c))
  color x s u a :=
    let i := A.color x (A.statesB.read s).1 a ((A.movesB.read u).1 a)
    ⟨i.val+1,by omega⟩
  ops x s u a c :=
    let p := A.statesB.read s
    let r := A.movesB.read u
    charge (A.ops x p.1 a (r.1 a) c) (p.2 c) (r.2 c)

def dual : AlternatingB l := ⟨A.dualGame,A.pack A.root (fun _ => true)⟩

abbrev W := A.dualGame.V A.dualGame.Counts
def atState (v : A.V) (z : A.Mask) : A.dualGame.P := (v.1.1,A.pack v.1.2 z)
def tracked (v : A.V) (z : A.Mask) : A.Count := fun c => if z c then v.2.2 c else 0

variable (t : InputTree l) (k : Nat)

private theorem bool_imp (x : Bool) (p : Prop) : (x = false ∨ p) ↔ (x = true → p) := by
  cases x <;> simp

theorem legal_iff (v : A.V) (z : A.Mask) (u : A.dualGame.U) :
    A.dualGame.enabledAt t (A.atState v z) u ↔
      ∀ a, (A.board t).legal v a → A.listed t v a ((A.movesB.read u).1 a) := by
  simp [Multi.Game.enabledAt,dualGame,atState,allowed,board,listed,bool_imp]

theorem offered_iff (v : A.V) (z : A.Mask) (u : A.dualGame.U) (a : A.U) :
    A.dualGame.offeredAt t (A.atState v z) u a ↔
      (A.board t).legal v a ∧ ∀ c, z c = true →
        A.op t v a ((A.movesB.read u).1 a) c ≠ .checkReset := by
  simp [Multi.Game.offeredAt,dualGame,atState,cont,op,board,bool_imp]

def newMask (v : A.V) (z : A.Mask) (u : A.dualGame.U) (a : A.U) : A.Mask := fun c =>
  active (A.op t v a ((A.movesB.read u).1 a) c) (z c) ((A.movesB.read u).2 c)

def flip (i : Fin (A.bound+1)) : A.dualGame.Priority := ⟨i.val+1,by dsimp [dualGame]; omega⟩

theorem advance_eq (v : A.V) (z : A.Mask) (u : A.dualGame.U) (a : A.U)
    (p : A.dualGame.Priority) :
    let w := A.next t v a ((A.movesB.read u).1 a)
    let y := A.newMask t v z u a
    Multi.Game.advance t (A.dualGame.original k) (A.atState v z,p,A.tracked v z) u a =
      (A.atState w y,A.flip w.2.1,A.tracked w y) := by
  dsimp only [Multi.Game.advance,Multi.Game.nextPos,Multi.Game.prAt,Multi.Game.opAt,
    Multi.Game.original,atState,newMask,dualGame,flip,next,op,tracked]
  simp only [unpack]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext c
  simp only [Counter.act,tracked,newMask,op]
  exact charge_spec _ _ _ _

private theorem parity_iff {p q : Nat → Nat} {b : Nat} (bd : ∀ i, p i ≤ b)
    (step : ∀ i, q (i+1) = p (i+1)+1) : MaxEven q ↔ ¬ MaxEven p := by
  constructor
  · rintro ⟨f,ef,rf,m,uf⟩ ⟨e,ee,re,n,ue⟩
    obtain ⟨i,hi,eq⟩ := re (m+1)
    obtain ⟨j,hj,eq'⟩ := rf (n+1)
    have a := uf i (by omega)
    have c := ue j (by omega)
    cases i <;> cases j <;> first | omega | skip
    rw [step] at a eq'
    omega
  · intro no
    obtain ⟨e,⟨N,top⟩,least⟩ := least_nat
      (p := fun e => ∃ N, ∀ n ≥ N, p n ≤ e) ⟨b,0,fun n _ => bd n⟩
    have freq : ∀ n, ∃ i ≥ n, p i = e := by
      intro n
      apply Classical.byContradiction
      intro absent
      have small (i : Nat) (hi : max n N ≤ i) : p i < e :=
        Nat.lt_of_le_of_ne (top i (by omega)) (fun eq => absent ⟨i,by omega,eq⟩)
      have := small _ (Nat.le_refl _)
      have := least (e-1) ⟨max n N,fun i hi => by have := small i hi; omega⟩
      omega
    have odd : e % 2 ≠ 0 := fun even => no ⟨e,even,freq,N,top⟩
    refine ⟨e+1,by omega,?_,N+1,?_⟩
    · intro n
      obtain ⟨i,hi,eq⟩ := freq (n+1)
      refine ⟨i,by omega,?_⟩
      cases i with
      | zero => omega
      | succ i => rw [step,eq]
    · rintro (_|i) hi
      · omega
      · rw [step]
        exact Nat.succ_le_succ (top _ (by omega))

theorem exclude (win : A.high t k) : ¬ A.dual.low t k := by
  classical
  obtain ⟨P,x,init⟩ := win
  change ¬ A.dualGame.Wins t k ([],A.pack A.root (fun _ => true))
  rintro ⟨R,y,root⟩
  let Z := {s : P.S × R.S × A.Mask //
    R.pos s.2.1 = (A.atState (P.pos s.1) s.2.2,(R.pos s.2.1).2.1,A.tracked (P.pos s.1) s.2.2)}
  let v (s : Z) : A.V := P.pos s.val.1
  let w (s : Z) : A.W := R.pos s.val.2.1
  let z (s : Z) := s.val.2.2
  let u (s : Z) : A.dualGame.U := R.play s.val.2.1
  let a (s : Z) : A.U := P.play s.val.1
  let d (s : Z) := (A.movesB.read (u s)).1 (a s)
  have link (s : Z) : w s = (A.atState (v s) (z s),(w s).2.1,A.tracked (v s) (z s)) :=
    s.property
  have listed (s : Z) : A.listed t (v s) (a s) (d s) := by
    have h : A.dualGame.enabledAt t (w s).1 (u s) := (R.legal _).2
    rw [link] at h
    exact (A.legal_iff t _ _ _).mp h _ (P.legal _)
  have live (s : Z) : ¬ (A.exits t k).stop (v s) (a s) (d s) :=
    fun stop => P.done _ _ stop (listed s)
  have offered (s : Z) : A.dualGame.offeredAt t (w s).1 (u s) (a s) := by
    rw [link]
    apply (A.offered_iff t _ _ _ _).mpr
    refine ⟨P.legal _,?_⟩
    intro c hz chk
    have cap : (w s).2.2 c ≤ k := (R.legal _).1 c
    rw [link] at cap
    have large : A.listed t (v s) (a s) (d s) ∧ A.large t k (v s) (a s) (d s) :=
      Classical.byContradiction (live s)
    exact Nat.not_lt_of_ge (by simpa only [tracked,hz,ite_true] using cap) (large.2 c chk)
  let x' (s : Z) := P.update s.val.1 (d s)
  let y' (s : Z) := R.update s.val.2.1 (a s)
  have advance (s : Z) :
      let m := A.newMask t (v s) (z s) (u s) (a s)
      R.pos (y' s) = (A.atState (P.pos (x' s)) m,A.flip (P.pos (x' s)).2.1,
        A.tracked (P.pos (x' s)) m) := by
    have hr : R.pos (y' s) = Multi.Game.advance t (A.dualGame.original k) (w s) (u s) (a s) :=
      R.step _ _ (fun stop => stop (offered s))
    have hp : P.pos (x' s) = A.next t (v s) (a s) (d s) := P.step _ _ (live s)
    rw [hr,hp,link]
    exact A.advance_eq t k _ _ _ _ _
  let f (s : Z) : Z := ⟨(x' s,y' s,A.newMask t (v s) (z s) (u s) (a s)),by
    dsimp only
    rw [advance]⟩
  let start : Z := ⟨(x,y,fun _ => true),by dsimp only; rw [init,root]; rfl⟩
  let s : Nat → Z := Nat.rec start (fun _ r => f r)
  have ps := P.inf (fun i => (s i).val.1) (fun i => d (s i))
    (fun i => live (s i)) (fun _ => rfl) false
  have rs := R.inf (fun i => (s i).val.2.1) (fun i => a (s i))
    (fun i stop => stop (offered (s i))) (fun _ => rfl) false
  apply (parity_iff (p := fun i => (v (s i)).2.1.val) (q := fun i => (w (s i)).2.1.val)
    (b := A.bound) (fun i => Nat.le_of_lt_succ (v (s i)).2.1.isLt) ?_).mp rs ps
  intro i
  exact congrArg (fun r : A.W => r.2.1.val) (advance (s i))


def mask (v : A.V) : A.Mask := fun c => decide (v.2.2 c ≤ k)
def keep (v : A.V) : A.Mask := fun c => decide (v.2.2 c < k)

private theorem active_spec (x : Nat) (o : SOp) :
    active o (decide (x ≤ k)) (decide (x < k)) = decide (Sharp.advance o x ≤ k) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq (p := Sharp.advance o x ≤ k)]
  cases o <;> simp [active,Sharp.advance] <;> omega

theorem exact_mask (v : A.V) (u : A.dualGame.U) (a : A.U)
    (eq : (A.movesB.read u).2 = A.keep k v) :
    A.newMask t v (A.mask k v) u a = A.mask k (A.next t v a ((A.movesB.read u).1 a)) := by
  funext c
  simp only [newMask,eq,mask,next,keep]
  exact active_spec _ _ _

theorem produce (lose : ¬ A.high t k) : A.dual.low t k := by
  classical
  obtain ⟨D⟩ := A.solved t k
  let L (v : A.V) := ¬ (A.board t).win (A.exits t k) v
  let Z := {v : A.V // L v} × A.dualGame.Priority
  let v (s : Z) := s.1.val
  let z (s : Z) := A.mask k (v s)
  let w (s : Z) : A.W := (A.atState (v s) (z s),s.2,A.tracked (v s) (z s))
  let r (s : Z) : A.Choice := (D.reply (v s),A.keep k (v s))
  let u (s : Z) : A.dualGame.U := (A.movesB.onto (r s)).choose
  have eq (s : Z) : A.movesB.read (u s) = r s := (A.movesB.onto (r s)).choose_spec
  have listed (s : Z) (a : A.U) (h : (A.board t).legal (v s) a) :
      A.listed t (v s) a (D.reply (v s) a) := by
    apply Classical.byContradiction
    intro no
    exact D.done _ _ s.1.property h (fun ok => no ok.1) no
  have legal (s : Z) : (Multi.Game.board t (A.dualGame.original k)).legal (w s) (u s) := by
    refine ⟨?_,(A.legal_iff t _ _ _).mpr ?_⟩
    · intro c
      change A.tracked (v s) (z s) c ≤ k
      simp only [tracked,z,mask,decide_eq_true_eq]
      split <;> omega
    · rw [eq]
      exact listed s
  let live (s : Z) (a : A.U) := A.dualGame.offeredAt t (w s).1 (u s) a
  have valid (s : Z) (a : A.U) (h : live s a) :
      (A.board t).legal (v s) a ∧ ¬(A.exits t k).stop (v s) a (D.reply (v s) a) := by
    obtain ⟨ha,hc⟩ := (A.offered_iff t (v s) (z s) (u s) a).mp h
    rw [eq] at hc
    refine ⟨ha,fun stop => stop ⟨listed s a ha,?_⟩⟩
    intro c check
    exact Nat.lt_of_not_ge (fun le => hc c (decide_eq_true le) check)
  let next (s : Z) (a : A.U) := A.next t (v s) a (D.reply (v s) a)
  let f (s : Z) (a : A.U) : Z := if h : live s a then
    (⟨next s a,D.step _ _ s.1.property (valid s a h).1 (valid s a h).2⟩,
      A.flip (next s a).2.1) else s
  have upd (s : Z) (a : A.U) (h : live s a) :
      v (f s a) = next s a ∧ (f s a).2 = A.flip (next s a).2.1 := by
    dsimp only [f]
    rw [dite_eq_left h]
    exact ⟨rfl,rfl⟩
  let start : Z := (⟨A.start,lose⟩,⟨0,by dsimp [dualGame]; omega⟩)
  change A.dualGame.Wins t k ([],A.pack A.root (fun _ => true))
  refine ⟨⟨Z,w,u,f,legal,fun _ _ _ => trivial,?_,?_⟩,start,?_⟩
  · intro s a ns
    have h : live s a := Classical.byContradiction ns
    have step := A.advance_eq t k (v s) (z s) (u s) a s.2
    dsimp only at step
    rw [A.exact_mask t k (v s) (u s) a (congrArg Prod.snd (eq s)),eq] at step
    dsimp only [w,z]
    rw [(upd s a h).1,(upd s a h).2]
    exact step.symm
  · intro s a ns st _
    have h (i) : live (s i) (a i) := Classical.byContradiction (ns i)
    have bad : ¬ MaxEven (fun i => (v (s i)).2.1.val) := by
      intro fair
      exact D.inf (fun i => v (s i)) a (s 0).1.property
        (fun i => (valid _ _ (h i)).1) (fun i => (valid _ _ (h i)).2)
        (fun i => by rw [st i]; exact (upd _ _ (h i)).1) (fun _ => fair)
    apply (parity_iff (p := fun i => (v (s i)).2.1.val) (q := fun i => (s i).2.val)
      (b := A.bound) (fun i => Nat.le_of_lt_succ (v (s i)).2.1.isLt) ?_).mpr bad
    intro i
    rw [st i,(upd _ _ (h i)).2,(upd _ _ (h i)).1]
    rfl
  · have eq' : z start = fun _ => true := by
      funext i
      exact decide_eq_true (Nat.zero_le k)
    dsimp only [w]
    rw [eq']
    rfl

theorem dual_iff : A.dual.low t k ↔ ¬ A.high t k :=
  ⟨fun h win => A.exclude t k win h,A.produce t k⟩

def convert := A.dual.convert

theorem polynomial :
    Poly A.dual.up ∧ Poly A.dual.down ∧
    (∀ b t, ¬ A.high t b → ¬ A.convert.high t (A.dual.up b)) ∧
    (∀ j t, ¬ A.convert.high t j → ¬ A.high t (A.dual.down j)) := by
  obtain ⟨p,q,u,d⟩ := A.dual.polynomial
  exact ⟨p,q,fun b t no => u b t ((A.dual_iff t b).mpr no),
    fun j t no => (A.dual_iff t _).mp (d j t no)⟩

end Cost.AlternatingS
