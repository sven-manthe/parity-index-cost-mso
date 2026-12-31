import Cost.Expansion

/-! To expand a row plan it is enough to rule out a defense at the
start. Along that defense nonreset steps among losing vertices form a
well-founded relation. A nonreset macro step descends in its transitive
closure, irrespective of how many routing edges it takes. -/
namespace Cost.Row.Lift
open Index.Round

theorem wellFounded {S : Type} {R : S → S → Prop}
    (no : ∀ f : Nat → S, (∀ i, R (f (i+1)) (f i)) → False) : WellFounded R := by
  constructor
  intro x
  apply Classical.byContradiction
  intro bad
  let L := {v : S // ¬ Acc R v}
  have next (v : L) : ∃ w : L, R w.val v.val := by
    apply Classical.byContradiction
    intro stuck
    apply v.property
    constructor
    intro y edge
    exact Classical.byContradiction fun ny => stuck ⟨⟨y,ny⟩,edge⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice next
  let a : Nat → L := Nat.rec ⟨x,bad⟩ (fun _ z => g z)
  exact no (fun i => (a i).val) (fun i => hg (a i))

theorem ends {S : Type} {R : S → S → Prop} (wf : WellFounded R)
    (a : Nat → S) (step : ∀ i, R (a (i+1)) (a i)) : False := by
  suffices all : ∀ x, Acc R x → ∀ i, a i = x → False from
    all _ (wf.apply _) 0 rfl
  intro x h
  induction h with
  | intro x _ ih =>
    rintro i rfl
    exact ih _ (step i) (i+1) rfl

variable {α : Type} {G : Game} {t : G.Tree} {b : Nat}

def Lost (t : G.Tree) (b : Nat) (v : G.Vertex) :=
  ¬ (Game.board t b).win (Game.exits t b) v

abbrev Defense (t : G.Tree) (b : Nat) :=
  (Game.board t b).Defense (Game.exits t b) (Lost t b)

variable (D : Defense t b)

def Down (w v : G.Vertex) := Lost t b v ∧
  ∃ a, (Game.board t b).legal v a ∧
    ¬ (Game.exits t b).stop v a (D.reply v a) ∧
    w = Game.advance t v a (D.reply v a) ∧ w.2 % 2 = 0

theorem descent : WellFounded (Down D) := by
  apply wellFounded
  intro f path
  obtain ⟨a,h⟩ := Classical.axiomOfChoice (fun i => (path i).2)
  apply D.inf f a (path 0).1 (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2.1)
  intro _
  refine ⟨0,rfl,fun i => ⟨i+1,by omega,(h i).2.2.2⟩,1,?_⟩
  rintro (_|i) ge
  · omega
  · exact Nat.le_of_eq (h i).2.2.2

abbrev Lower (w v : G.Vertex) := Relation.TransGen (Down D) w v


theorem reply {v : G.Vertex} (lose : Lost t b v) (cap : v.2 / 2 ≤ b) (a : G.Move)
    (ena : Game.legal t v.1 a) :
    ∃ (o : Op) (w : G.Vertex), Fires t v.1 a o w.1 ∧ Lost t b w ∧
      w.2 / 2 = o.act (v.2 / 2) ∧ (o ≠ .reset → Lower D w v) := by
  let d := D.reply v a
  have listed : Game.listed t v.1 a d :=
    Classical.byContradiction (fun h => D.done v a lose ⟨cap,ena⟩ h trivial)
  have live : ¬ (Game.exits t b).stop v a d := fun nh => nh listed
  refine ⟨Game.op t v.1 a d,Game.advance t v a d,⟨d,listed,rfl,rfl⟩,
    D.step v a lose ⟨cap,ena⟩ live,Op.charge _ _,fun nr =>
      .single ⟨lose,a,⟨cap,ena⟩,live,rfl,?_⟩⟩
  simp [Game.advance,Op.pack,nr]

variable {T : Tree α} {X : Deco} {p₀ : G.Pos}

theorem forced (E : Expansion t T X p₀) {p q : G.Pos} {o : Op} {v : G.Vertex}
    (lose : Lost t b v) (cap : v.2 / 2 ≤ b) (atV : v.1 = p)
    (force : Forced t p o q) :
    ∃ w : G.Vertex, w.1 = q ∧ Lost t b w ∧ w.2 / 2 = o.act (v.2 / 2) ∧
      (o ≠ .reset → Lower D w v) := by
  subst p
  let a := E.move false
  obtain ⟨u,w,f,l,c,d⟩ := reply D lose cap a (E.enabled _ _)
  obtain ⟨rfl,eq⟩ := (force a).2 _ _ f
  exact ⟨w,eq,l,c,d⟩

include D in
theorem no_bill (E : Expansion t T X p₀) {p : G.Pos} {k} (bill : Finish t p k)
    (v : G.Vertex) (atV : v.1 = p) (lose : Lost t b v) (cap : v.2 / 2 + k ≤ b) : False := by
  induction bill generalizing v with
  | done empty =>
    obtain ⟨o,w,h,_⟩ := reply D lose cap (E.move false) (E.enabled _ _)
    subst_vars
    exact empty _ _ _ h
  | skip edge _ ih =>
    obtain ⟨w,eq,l,c,_⟩ := forced D E lose (by omega) atV edge
    exact ih w eq l (by rw [c]; exact cap)
  | pay edge _ ih =>
    obtain ⟨w,eq,l,c,_⟩ := forced D E lose (by omega) atV edge
    exact ih w eq l (by rw [c,Op.act]; omega)

theorem travel (E : Expansion t T X p₀) {p : G.Pos} {F : G.Pos → Prop}
    (path : Skips t F p) {u : G.Vertex} {o : Op} (v : G.Vertex) (atV : v.1 = p)
    (lose : Lost t b v) (cap : v.2 / 2 ≤ b) (down : o ≠ .reset → Lower D v u) :
    ∃ w : G.Vertex, F w.1 ∧ Lost t b w ∧ w.2 / 2 = v.2 / 2 ∧
      (o ≠ .reset → Lower D w u) := by
  induction path generalizing v with
  | here ok => exact ⟨v,atV.symm ▸ ok,lose,rfl,down⟩
  | step edge _ ih =>
    obtain ⟨w,eq,l,c,d⟩ := forced D E lose cap atV edge
    obtain ⟨y,h,yL,yC,desc⟩ := ih w eq l (by rw [c]; exact cap)
      (fun nr => (d (by decide)).trans (down nr))
    exact ⟨y,h,yL,yC.trans c,desc⟩


theorem lift (E : Expansion t T X p₀) (P : Plan T X b) : Game.Wins t b p₀ := by
  apply Classical.byContradiction
  intro lost
  obtain ⟨D⟩ := (Game.board t b).solved (Game.exits t b) (fun _ => 2)
    (fun v _ _ _ _ _ => Nat.mod_lt v.2 (by decide : 0 < 2))
  let S := {x : P.S × G.Vertex //
    E.R (P.loc x.1) x.2.1 ∧ Lost t b x.2 ∧ x.2.2 / 2 = P.charge x.1}
  have start : Nonempty S := by
    obtain ⟨o,w,h,l,c,_⟩ := reply D (v := (p₀,0)) lost (by simp)
      (E.move false) (E.enabled _ _)
    obtain ⟨rfl,a,ha⟩ := E.only _ _ _ h
    exact ⟨⟨(P.init a,w),by simpa only [P.init_loc] using ha,l,by simp [c,P.init_charge,Op.act]⟩⟩
  have next (x : S) : ∃ (y : S) (o : Op), P.link x.val.1 o y.val.1 ∧
      (o ≠ .reset → Lower D y.val.2 x.val.2) := by
    obtain ⟨⟨s,v⟩,atV,l,c⟩ := x
    rcases E.matchAt _ _ atV with ⟨k,bill,finish⟩ | ⟨_,_,sim⟩
    · exact False.elim (no_bill D E finish v rfl l (by rw [c]; exact bill.price P))
    obtain ⟨o,w,h,loss,charge,desc⟩ := reply D l (by rw [c]; exact P.cap s)
      (E.move (P.higher s)) (E.enabled _ _)
    obtain ⟨z,step,path⟩ := sim _ _ _ h
    rw [E.decode] at step
    obtain ⟨u,loc,cost,link⟩ := P.step s o z step
    have cz : w.2 / 2 = P.charge u := by rw [charge,c,cost]
    obtain ⟨q,f,lq,eq,down⟩ := travel D E path w rfl loss (by rw [cz]; exact P.cap u) desc
    exact ⟨⟨(u,q),by simpa only [loc] using f,lq,eq.trans cz⟩,o,link,down⟩
  obtain ⟨g,hs⟩ := Classical.axiomOfChoice next
  obtain ⟨o,h⟩ := Classical.axiomOfChoice hs
  let a : Nat → S := Nat.rec (Classical.choice start) (fun _ x => g x)
  obtain ⟨m,tail⟩ := P.fair (fun i => (a i).val.1) (fun i => o (a i))
    (fun i => (h (a i)).1)
  exact ends (descent D).transGen (fun i => (a (m+i)).val.2)
    (fun i => (h (a (m+i))).2 (tail _ (by omega)))

end Cost.Row.Lift
