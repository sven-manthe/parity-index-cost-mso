import Index.Pair.Solve

/-! Private games at a fixed joint labelling. The input letter includes
the instruction shared by every private history at this address.
The cap is imposed even at the target of the last edge. -/
namespace Cost

inductive Op where
  | skip | pay | reset
deriving DecidableEq

def Op.act (c : Nat) : Op → Nat
  | .skip => c
  | .pay => c+1
  | .reset => 0

/-- Pack the charge with the incoming reset bit, preferring false on ties. -/
def Op.pack (w : Nat) (o : Op) := 2 * o.act (w/2) + (decide (o = .reset)).toNat

theorem Op.charge (o : Op) (w : Nat) : o.pack w / 2 = o.act (w/2) := by
  cases o <;> simp [pack] <;> omega

theorem Op.mono (o : Op) {w v : Nat} (le : w ≤ v) : o.pack w ≤ o.pack v := by
  cases o <;> simp [pack,act] <;> omega

structure Game where
  letters : Nat
  states : Nat
  moves : Nat
  replies : Nat
  enabled : Fin letters → Fin states → Fin moves → Bool
  /-- Extra slot permits a total table even for a game with no replies. -/
  offered : Fin letters → Fin states → Fin moves → Fin (replies+1) → Bool
  edge : Fin letters → Fin states → Fin moves → Fin (replies+1) → Bool × Fin states × Op

namespace Game
open Index.Round
variable (G : Game)
abbrev Tree := List Bool → Fin G.letters
abbrev Pos := List Bool × Fin G.states
abbrev Move := Fin G.moves
abbrev Reply := Fin (G.replies+1)
abbrev Vertex := G.Pos × Nat

variable {G} (t : G.Tree)
def legal (p : G.Pos) (a : G.Move) := G.enabled (t p.1) p.2 a = true
def listed (p : G.Pos) (a : G.Move) (r : G.Reply) := G.offered (t p.1) p.2 a r = true
def op (p : G.Pos) (a : G.Move) (r : G.Reply) := (G.edge (t p.1) p.2 a r).2.2
def dest (p : G.Pos) (a : G.Move) (r : G.Reply) : G.Pos :=
  let e := G.edge (t p.1) p.2 a r
  (p.1 ++ [e.1],e.2.1)

def advance (v : G.Vertex) (a : G.Move) (r : G.Reply) : G.Vertex :=
  (dest t v.1 a r, (op t v.1 a r).pack v.2)

def board (b : Nat) : Index.Pair.Game where
  V := G.Vertex
  U := G.Move
  D := G.Reply
  defaultD := 0
  legal := fun v a => v.2 / 2 ≤ b ∧ legal t v.1 a
  next := advance t
  pr := fun _ v => v.2 % 2

/-- Unlisted slots impose no obligations. With no listed reply all
slots exit successfully. No enabled move loses, as does overflow. -/
def exits (b : Nat) : (board t b).Exit where
  stop := fun v a r => ¬ listed t v.1 a r
  ok := fun _ _ _ => True

/-- A plan has arbitrary memory, one enabled offer at every live state
and an update for each actual reply. Both parity coordinates ask for
only finitely many resets. -/
def Wins (b : Nat) (p : G.Pos) := (board t b).win (exits t b) (p,0)

structure Table (G : Game) where
  reply : G.Pos → G.Move → G.Reply
  flag : G.Pos → G.Move → Bool

def Valid (T : G.Table) :=
  ∀ p a, legal t p a → (∃ r, listed t p a r) → listed t p a (T.reply p a)

variable (T : G.Table)
def action (p : G.Pos) (a : G.Move) := op t p a (T.reply p a)
def Marked (p : G.Pos) (a : G.Move) := action t T p a = .pay ∧ T.flag p a = true

/-- Sequences beyond a finite witness are unrestricted. -/
structure Trace (G : Game) where
  v : Nat → G.Vertex
  a : Nat → G.Move

variable (p : G.Pos) (s : G.Trace)
def Live (i : Nat) :=
  legal t (s.v i).1 (s.a i) ∧ listed t (s.v i).1 (s.a i) (T.reply (s.v i).1 (s.a i)) ∧
  s.v (i+1) = advance t (s.v i) (s.a i) (T.reply (s.v i).1 (s.a i))

def Stop (i : Nat) := legal t (s.v i).1 (s.a i) ∧ ¬ ∃ r, listed t (s.v i).1 (s.a i) r

def Quiet := ∃ n, ∀ i ≥ n, action t T (s.v i).1 (s.a i) = .skip

def Cheap (b : Nat) := ∃ s : G.Trace, s.v 0 = (p,0) ∧
  ((∃ n, Stop t s n ∧ (∀ i < n, Live t T s i) ∧ ∀ i ≤ n, (s.v i).2 / 2 ≤ b) ∨
   ((∀ i, Live t T s i) ∧ Quiet t T s ∧ ∀ i, (s.v i).2 / 2 ≤ b))

def Clear (i : Nat) := Live t T s i ∧ ¬ Marked t T (s.v i).1 (s.a i)

/-- The only numerical test is at the target of the first declared
payment. The qualitative alternatives do not inspect the charge. -/
def AnswerWith (test : G.Trace → Nat → Prop) := ∃ s : G.Trace, s.v 0 = (p,0) ∧
  ((∃ n, Stop t s n ∧ ∀ i < n, Clear t T s i) ∨
   (∃ n, (∀ i < n, Clear t T s i) ∧ Live t T s n ∧
      Marked t T (s.v n).1 (s.a n) ∧ test s (n+1)) ∨
   ((∀ i, Clear t T s i) ∧ Quiet t T s))


def Answer (b : Nat) := AnswerWith t T p (fun s n => (s.v n).2 / 2 ≤ b)

variable {t T p s} {b : Nat}

theorem cheap_answer (h : Cheap t T p b) : Answer t T p b := by
  obtain ⟨s,start,finish⟩ := h
  refine ⟨s,start,?_⟩
  let m i := Marked t T (s.v i).1 (s.a i)
  rcases finish with ⟨n,stop,live,cap⟩ | ⟨live,quiet,cap⟩
  · by_cases occurs : ∃ i, i < n ∧ m i
    · obtain ⟨i,⟨lt,hit⟩,first⟩ := least_nat occurs
      exact .inr (.inl ⟨i,fun j hj => ⟨live j (by omega),fun h =>
        Nat.not_le_of_lt hj (first _ ⟨by omega,h⟩)⟩,live i lt,hit,cap _ lt⟩)
    · exact .inl ⟨n,stop,fun i hi => ⟨live i hi,fun h => occurs ⟨i,hi,h⟩⟩⟩
  · by_cases occurs : ∃ i, m i
    · obtain ⟨i,hit,first⟩ := least_nat occurs
      exact .inr (.inl ⟨i,fun j hj => ⟨live j,fun h =>
        Nat.not_le_of_lt hj (first _ h)⟩,live i,hit,cap _⟩)
    · exact .inr (.inr ⟨fun i => ⟨live i,fun h => occurs ⟨i,h⟩⟩,quiet⟩)

private theorem quiet_of_fair (live : ∀ i, Live t T s i)
    (fair : Index.MaxEven (fun i => (s.v i).2 % 2))
    (cap : ∀ i, (s.v i).2 / 2 ≤ b) : Quiet t T s := by
  obtain ⟨e,even,freq,n,bd⟩ := fair
  obtain ⟨i,_,he⟩ := freq 0
  dsimp only at he
  have ez : e = 0 := by omega
  obtain ⟨k,⟨j,hj,eq⟩,top⟩ := greatest_nat
    (p := fun k => ∃ j ≥ n, (s.v j).2 / 2 = k)
    ⟨_,n,Nat.le_refl _,rfl⟩ (b := b) (by rintro _ ⟨a,_,rfl⟩; exact cap a)
  have step (l : Nat) (hl : j ≤ l) (hk : (s.v l).2 / 2 = k) :
      action t T (s.v l).1 (s.a l) = .skip ∧ (s.v (l+1)).2 / 2 = k := by
    have le := top _ ⟨l+1,by omega,rfl⟩
    have no := bd (l+1) (by omega)
    dsimp only at no
    have next : (s.v (l+1)).2 = (action t T (s.v l).1 (s.a l)).pack (s.v l).2 :=
      congrArg Prod.snd (live l).2.2
    cases a : action t T (s.v l).1 (s.a l) <;> rw [a] at next <;>
      simp [Op.pack,Op.act] at next <;> first | exact ⟨rfl,by omega⟩ | omega
  refine ⟨j,fun l hl => (step l hl ?_).1⟩
  induction hl with
  | refl => exact eq
  | step hi ih => exact (step _ hi ih).2

theorem wins_cheap (w : Wins t b p) (ok : Valid t T) : Cheap t T p b := by
  classical
  obtain ⟨P,x,init⟩ := w
  let d (y : P.S) := T.reply (P.pos y).1 (P.play y)
  let f : Nat → P.S := Nat.rec x (fun _ y => P.update y (d y))
  let s : G.Trace := ⟨fun i => P.pos (f i),fun i => P.play (f i)⟩
  have cap (i : Nat) : (s.v i).2 / 2 ≤ b := (P.legal (f i)).1
  have leg (i : Nat) : legal t (s.v i).1 (s.a i) := (P.legal (f i)).2
  have cont (i : Nat) (ns : ¬ Stop t s i) :
      ¬ (exits t b).stop (P.pos (f i)) (P.play (f i)) (d (f i)) :=
    fun h => h (ok _ _ (leg i) (Classical.byContradiction fun no => ns ⟨leg i,no⟩))
  have live (i : Nat) (ns : ¬ Stop t s i) : Live t T s i :=
    ⟨leg i,Classical.byContradiction (cont i ns),P.step _ _ (cont i ns)⟩
  refine ⟨s,init,?_⟩
  by_cases stops : ∃ i, Stop t s i
  · obtain ⟨i,h,min⟩ := least_nat stops
    exact .inl ⟨i,h,fun j hj => live j (fun g => Nat.not_le_of_lt hj (min j g)),fun j _ => cap j⟩
  · have no (i) : ¬ Stop t s i := fun h => stops ⟨i,h⟩
    have all (i) := live i (no i)
    have fair := P.inf f (fun i => d (f i)) (fun i => cont i (no i)) (fun _ => rfl) false
    exact .inr ⟨all,quiet_of_fair all fair cap,cap⟩


/-- For every losing start the same table works, even though its
entries have no charge or incoming flag argument. -/
private structure Defense (t : G.Tree) (b : Nat) where
  L : G.Pos → Nat
  T : G.Table
  valid : Valid t T
  start : ∀ p, ¬ Wins t b p → L p = 0
  next : ∀ p a, L p / 2 ≤ b → legal t p a →
    listed t p a (T.reply p a) ∧
    L (dest t p a (T.reply p a)) ≤ (action t T p a).pack (L p) ∧
    (Marked t T p a ↔ b < (action t T p a).pack (L p) / 2)
  noTail : ∀ (ps : Nat → G.Pos) (as : Nat → G.Move),
    (∀ i, L (ps i) / 2 ≤ b) → (∀ i, legal t (ps i) (as i)) →
    (∀ i, action t T (ps i) (as i) = .skip) →
    (∀ i, ps (i+1) = dest t (ps i) (as i) (T.reply (ps i) (as i))) →
    (∀ i, L (ps (i+1)) = L (ps i)) → False

private theorem defense (t : G.Tree) (b : Nat) : Nonempty (Defense t b) := by
  classical
  let loses (p : G.Pos) (w : Nat) := ¬ (board t b).win (exits t b) (p,w)
  have ex (p) : ∃ w, loses p w := by
    refine ⟨2*(b+1),?_⟩
    rintro ⟨P,x,eq⟩
    have le : (P.pos x).2 / 2 ≤ b := (P.legal x).1
    rw [eq] at le
    dsimp at le
    omega
  let L p := (least_nat (ex p)).choose
  have loss (p) : loses p (L p) := (least_nat (ex p)).choose_spec.1
  have least (p w) : loses p w → L p ≤ w := (least_nat (ex p)).choose_spec.2 w
  obtain ⟨D⟩ := (board t b).solved (exits t b) (fun _ => 2)
    (fun v _ _ _ _ _ => Nat.mod_lt v.2 (by decide : 0 < 2))
  let r (p : G.Pos) (a : G.Move) : G.Reply := D.reply (p,L p) a
  have good (p a) (le : L p / 2 ≤ b) (leg : legal t p a) : listed t p a (r p a) :=
    Classical.byContradiction fun h => D.done (p,L p) a (loss p) ⟨le,leg⟩ h trivial
  let f (p : G.Pos) (a : G.Move) : G.Reply :=
    if L p / 2 ≤ b then r p a else
    if h : ∃ d, listed t p a d then h.choose else (0 : G.Reply)
  let U : G.Table := ⟨f,fun p a => decide (b < (op t p a (f p a)).pack (L p) / 2)⟩
  have useR (p a) (le : L p / 2 ≤ b) : U.reply p a = r p a := by simp [U,f,le]
  refine ⟨⟨L,U,?_,?_,?_,?_⟩⟩
  · intro p a leg has
    by_cases le : L p / 2 ≤ b
    · rw [useR _ _ le]
      exact good p a le leg
    · change listed t p a (f p a)
      unfold f
      split
      · contradiction
      exact has.choose_spec
  · intro p lose
    exact Nat.eq_zero_of_le_zero (least p 0 lose)
  · intro p a le leg
    refine ⟨useR p a le ▸ ?_,?_,?_⟩
    · exact good p a le leg
    · unfold action
      rw [useR _ _ le]
      exact least _ _ (D.step (p,L p) a (loss p) ⟨le,leg⟩
        (fun h => h (good p a le leg)))
    · change (_ ∧ decide (b < (action t U p a).pack (L p) / 2) = true) ↔ _
      rw [decide_eq_true_eq,Op.charge]
      cases action t U p a <;> simp [Op.act] <;> omega
  · intro ps as le leg skip step same
    let v i := (ps i,L (ps i))
    have edge (i) : v (i+1) = advance t (v i) (as i) (r (ps i) (as i)) := by
      have sk := skip i
      have e := step i
      unfold action at sk
      rw [useR _ _ (le i)] at sk e
      apply Prod.ext
      · exact e
      · change L (ps (i+1)) = (op t (ps i) (as i) (r (ps i) (as i))).pack (L (ps i))
        rw [sk]
        have h := least _ _ (D.step (ps i,L (ps i)) (as i) (loss _) ⟨le i,leg i⟩
          (fun h => h (good _ _ (le i) (leg i))))
        change L (dest t (ps i) (as i) (r (ps i) (as i))) ≤
          (op t (ps i) (as i) (r (ps i) (as i))).pack (L (ps i)) at h
        rw [← e,sk] at h
        have := same i
        simp only [Op.pack,Op.act,reduceCtorEq,decide_false,Bool.toNat_false] at h ⊢
        omega
    apply D.inf v as (loss _) (fun i => ⟨le i,leg i⟩)
      (fun i h => h (good _ _ (le i) (leg i))) edge
    intro _
    have zero (i) : (v (i+1)).2 % 2 = 0 := by
      rw [edge]
      have sk := skip i
      unfold action at sk
      rw [useR _ _ (le i)] at sk
      change (op t (ps i) (as i) (r (ps i) (as i))).pack (L (ps i)) % 2 = 0
      rw [sk]
      simp [Op.pack]
    refine ⟨0,rfl,fun n => ⟨n+1,by omega,zero n⟩,1,?_⟩
    rintro (_|i) h
    · omega
    · exact Nat.le_of_eq (zero i)


private theorem refutes (D : Defense t b) (lose : ¬ Wins t b p) :
    ¬ Answer t D.T p b := by
  rintro ⟨s,start,w⟩
  let l i := D.L (s.v i).1
  have inv (n : Nat) (path : ∀ i < n, Clear t D.T s i) :
      l n / 2 ≤ b ∧ l n ≤ (s.v n).2 := by
    induction n with
    | zero => simp [l,start,D.start p lose]
    | succ i ih =>
      obtain ⟨ok,le⟩ := ih (fun j hj => path j (by omega))
      obtain ⟨⟨leg,_,edge⟩,unmarked⟩ := path i (by omega)
      obtain ⟨_,low,mark⟩ := D.next _ _ ok leg
      have small := Nat.le_of_not_lt (fun h => unmarked (mark.mpr h))
      unfold l
      rw [edge]
      exact ⟨Nat.le_trans (Nat.div_le_div_right low) small,
        Nat.le_trans low (Op.mono _ le)⟩
  rcases w with ⟨n,⟨leg,none⟩,path⟩ | ⟨n,path,⟨leg,_,edge⟩,hit,cap⟩ | ⟨path,n,quiet⟩
  · exact none ⟨_,(D.next _ _ (inv n path).1 leg).1⟩
  · obtain ⟨ok,le⟩ := inv n path
    have big := (D.next _ _ ok leg).2.2.mp hit
    rw [edge] at cap
    exact Nat.not_lt_of_le cap (Nat.lt_of_lt_of_le big
      (Nat.div_le_div_right (Op.mono _ le)))
  · have ok i := (inv i (fun j _ => path j)).1
    have down (i) (hi : n ≤ i) : l (i+1) ≤ l i := by
      obtain ⟨leg,_,edge⟩ := (path i).1
      have low := (D.next _ _ (ok i) leg).2.1
      rw [quiet i hi] at low
      unfold l
      rw [edge]
      apply Nat.le_trans low
      simp [Op.pack,Op.act]
      omega
    obtain ⟨k,⟨j,hj,hk⟩,least⟩ := least_nat
      (p := fun k => ∃ j ≥ n, l j = k) ⟨_,n,Nat.le_refl _,rfl⟩
    have stable (i : Nat) : l (j+i) = k := by
      induction i with
      | zero => exact hk
      | succ i ih =>
        exact Nat.le_antisymm (Nat.le_trans (down (j+i) (by omega)) (Nat.le_of_eq ih))
          (least _ ⟨j+(i+1),by omega,rfl⟩)
    exact D.noTail (fun i => (s.v (j+i)).1) (fun i => s.a (j+i))
      (fun i => ok _) (fun i => (path _).1.1) (fun i => quiet _ (by omega))
      (fun i => congrArg Prod.fst (path (j+i)).1.2.2)
      (fun i => (stable (i+1)).trans (stable i).symm)

/-- One charge-blind table at once for all losing starts at this cap. -/
theorem simultaneous (t : G.Tree) (b : Nat) :
    ∃ T : G.Table, Valid t T ∧ ∀ p, ¬ Wins t b p → ¬ Answer t T p b := by
  obtain ⟨D⟩ := defense t b
  exact ⟨D.T,D.valid,fun _ => refutes D⟩

theorem marked_iff : Wins t b p ↔ ∀ T, Valid t T → Answer t T p b := by
  refine ⟨fun win _ h => cheap_answer (wins_cheap win h),fun all => ?_⟩
  obtain ⟨T,ok,bad⟩ := simultaneous t b
  exact Classical.byContradiction fun h => bad p h (all T ok)

/-- Here the flag field is ignored by both validity and cheapness. -/
theorem plain_iff : Wins t b p ↔ ∀ T, Valid t T → Cheap t T p b :=
  ⟨fun win _ => wins_cheap win,fun all => marked_iff.mpr fun T ok => cheap_answer (all T ok)⟩

end Game
end Cost
