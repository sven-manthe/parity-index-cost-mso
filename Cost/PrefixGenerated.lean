import Cost.PrefixDeactivate

namespace Cost.Prefix.Deactivate
open Index Index.Factor
open Index.Factor.Odd (pref)
open Index.Limit

variable {l n : Nat} (T : TreeTable l)

structure Generator (l n : Nat) where
  start : Fin n
  next : Fin n → Bool → Fin n
  label : Fin n → Fin l

namespace Generator
variable (G : Generator l n)
def node (a : Addr) := a.foldl G.next G.start
def tree : InputTree l := fun a => G.label (G.node a)

theorem at_child (a : Addr) (d : Bool) : G.node (a++[d]) = G.next (G.node a) d := by
  simp [node,List.foldl_append]

def aut : Aut l where
  states := n
  initial q := decide (q = G.start)
  priority _ := 0
  delta a q x y := decide (a = G.label q ∧ x = G.next q false ∧ y = G.next q true)

theorem initial_iff {q : Fin n} : G.aut.initial q ↔ q = G.start := by simp [aut]

theorem delta_iff {a : Fin l} {q x y : Fin n} :
    G.aut.delta a q x y ↔ a = G.label q ∧ x = G.next q false ∧ y = G.next q true := by
  simp [aut]

theorem singleton (t : InputTree l) : G.aut.accepts t ↔ t = G.tree := by
  constructor
  · rintro ⟨q,⟨init,step⟩,_⟩
    have target (a : Addr) : q a = G.node a := by
      induction a using Labeling.snocInd with
      | nil => exact (initial_iff G).mp init
      | snoc a d ih =>
        rw [at_child,← ih]
        have leg : t a = G.label (q a) ∧ q (a++[false]) = G.next (q a) false ∧
          q (a++[true]) = G.next (q a) true := (delta_iff G).mp (step a)
        cases d
        · exact leg.2.1
        · exact leg.2.2
    funext a
    have leg : t a = G.label (q a) ∧ q (a++[false]) = G.next (q a) false ∧
      q (a++[true]) = G.next (q a) true := (delta_iff G).mp (step a)
    simpa [tree,target] using leg.1
  · rintro rfl
    refine ⟨G.node,⟨by simp [aut,node],fun a => ?_⟩,fun _ => ?_⟩
    · simp [aut,tree,at_child]
    · exact ⟨0,rfl,fun x => ⟨x,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩
end Generator

variable (G : Generator l n)

abbrev jointly := joint T (guard G.aut)

def projectV (v : (jointly T G).State) : (task T).State := (v.1.1,v.2)
def projectU (u : (jointly T G).U) : U T := (u.1,u.2.1)

theorem joint_start (x : (jointly T G).V) (init : (jointly T G).initial x) :
    x = (T.start,G.start) := by
  have h := Bool.and_eq_true_iff.mp init
  exact Prod.ext (of_decide_eq_true h.1) ((G.initial_iff).mp h.2)

theorem joint_initial : (jointly T G).initial (T.start,G.start) := by
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,G.initial_iff.mpr rfl⟩

theorem joint_legal {v : (jointly T G).State} {u : (jointly T G).U} (can : (jointly T G).can v u) :
    (task T).can (projectV T G v) (projectU T G u) ∧
      u.1 = G.label v.1.2 ∧ u.2.2.1 = G.next v.1.2 false ∧ u.2.2.2 = G.next v.1.2 true := by
  have ⟨legal,checks⟩ := (Task.can_iff _).mp can
  have ⟨S,gen⟩ := Bool.and_eq_true_iff.mp legal
  exact ⟨(Task.can_iff _).mpr ⟨S,checks⟩,G.delta_iff.mp gen⟩

theorem joint_node {v : (jointly T G).State} {u : (jointly T G).U}
    (can : (jointly T G).can v u) (d : D T) :
    ((jointly T G).move v u d).1.2 = G.next v.1.2 d.1 := by
  have ⟨_,_,left,right⟩ := joint_legal T G can
  change (if d.1 then u.2.2.2 else u.2.2.1) = _
  cases hd : d.1
  · simpa only [hd, Bool.false_eq_true, ite_false] using left
  · simpa only [hd, ite_true] using right

theorem joint_accept (v : Nat → (jointly T G).State) (u : Nat → (jointly T G).U) (d : Nat → D T) :
    (jointly T G).arena.Accept v u d ↔
      (task T).arena.Accept (fun i => projectV T G (v i)) (fun i => projectU T G (u i)) d := by
  exact ((Task.accept_iff (jointly T G) v u d)).trans
    ((Task.accept_iff (task T) (fun i => projectV T G (v i))
      (fun i => projectU T G (u i)) d).symm)


def embedV (a : Addr) (v : (task T).State) : (jointly T G).State :=
  ((v.1,G.node a),v.2)

def embedU (a : Addr) (u : U T) : (jointly T G).U :=
  (u.1,u.2,G.next (G.node a) false,G.next (G.node a) true)

theorem embedLegal {a : Addr} {v : Q T} {u : U T}
    (h : (game T G.tree).legal (a,v) u) :
    (jointly T G).can (embedV T G a v.1) (embedU T G a u) := by
  have ⟨leg,check⟩ := (Task.can_iff _).mp h.2
  exact (Task.can_iff _).mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨leg,G.delta_iff.mpr ⟨h.1,rfl,rfl⟩⟩,check⟩

theorem embedNext (a : Addr) (v : (task T).State) (u : U T) (d : D T) :
    embedV T G (a++[d.1]) ((task T).move v u d) =
      (jointly T G).move (embedV T G a v) (embedU T G a u) d := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change G.node (a++[d.1]) = if d.1 then G.next (G.node a) true else G.next (G.node a) false
      rw [G.at_child]
      cases d.1 <;> rfl
  · rfl

theorem test_yes_win (yes : (jointly T G).test solver = true) :
    (game T G.tree).win (game T G.tree).ongoing ([],root T) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨defense⟩ := solved T G.tree
  obtain ⟨x,_,cond⟩ := List.any_eq_true.mp yes
  obtain ⟨first,win⟩ := Bool.and_eq_true_iff.mp cond
  obtain ⟨H⟩ := solver.yes _ _ win
  let reply (a : Addr) (h : H.S) (m : Memory T) : D T :=
    defense.reply (a,projectV T G (H.pos h),m) (projectU T G (H.play h))
  let trajectory : Nat → Addr × H.S × Memory T := Nat.rec ([],H.start,Monitor.start (task T).arena)
    (fun _ z =>
      let d := reply z.1 z.2.1 z.2.2
      (z.1++[d.1],H.update z.2.1 d,Monitor.step (task T).arena z.2.2
        (projectV T G (H.pos z.2.1),projectU T G (H.play z.2.1),d)))
  let v i := ((trajectory i).1,projectV T G (H.pos (trajectory i).2.1),(trajectory i).2.2)
  let u i := projectU T G (H.play (trajectory i).2.1)
  let d i := reply (trajectory i).1 (trajectory i).2.1 (trajectory i).2.2
  have live i : G.node (trajectory i).1 = (H.pos (trajectory i).2.1).1.2 := by
    induction i with
    | zero =>
      change G.start = (H.pos H.start).1.2
      rw [H.init,joint_start T G x first]
      rfl
    | succ i ih =>
      change G.node ((trajectory i).1++[(d i).1]) = (H.pos (H.update (trajectory i).2.1 (d i))).1.2
      rw [G.at_child,ih]
      erw [H.step (trajectory i).2.1 (d i)]
      exact (joint_node T G (H.legal _) _).symm
  have start : v 0 = ([],root T) := by
    change ([],projectV T G (H.pos H.start),Monitor.start (task T).arena) = _
    rw [H.init,joint_start T G x first]
    rfl
  have fair := H.fair (fun i => (trajectory i).2.1) d rfl (fun _ => rfl)
  have fair' := (joint_accept T G _ _ _).mp fair
  apply defense.inf v u (by rw [start]; exact no)
  · intro i
    have h := joint_legal T G (H.legal (trajectory i).2.1)
    exact ⟨h.2.1.trans (congrArg G.label (live i)).symm,h.1⟩
  · exact fun _ h => h
  · intro i
    change ((trajectory i).1++[(d i).1], projectV T G (H.pos (H.update (trajectory i).2.1 (d i))), _) =
      (game T G.tree).next (v i) (u i) (d i)
    erw [H.step (trajectory i).2.1 (d i)]
    rfl
  · intro _
    exact (Monitor.fair_iff (s := fun i => (trajectory i).2.2) (fun _ => rfl)).mpr fair' false

theorem test_no_loss (no : (jointly T G).test solver = false) :
    ¬ (game T G.tree).win (game T G.tree).ongoing ([],root T) := by
  rintro ⟨P,x,ini⟩
  let F := jointly T G
  let x0 : F.V := (T.start,G.start)
  have no0 : solver.test F.arena (F.beginAt x0) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have y : F.test solver = true := List.any_eq_true.mpr ⟨x0,F.vertices.covers _,
      Bool.and_eq_true_iff.mpr ⟨joint_initial T G,yes⟩⟩
    rw [no] at y
    cases y
  obtain ⟨H⟩ := solver.no F.arena (F.beginAt x0) no0
  let loc (p : P.S) := embedV T G (P.pos p).1 (P.pos p).2.1
  let action (p : P.S) := embedU T G (P.pos p).1 (P.play p)
  let play (p : P.S) (h : H.S) := H.reply h (loc p) (action p)
  let z : Nat → P.S × H.S := Nat.rec (x,H.start) (fun _ p =>
    (P.update p.1 (play p.1 p.2),H.update p.2 (loc p.1) (action p.1)))
  let d i := play (z i).1 (z i).2
  have legal (i : Nat) : F.can (loc (z i).1) (action (z i).1) := embedLegal T G (P.legal _)
  have st (i : Nat) : P.pos (z (i+1)).1 = (game T G.tree).next (P.pos (z i).1) (P.play (z i).1) (d i) :=
    P.step _ _ (fun h => h)
  have bad := H.unfair (fun i => (z i).2) (fun i => loc (z i).1) (fun i => action (z i).1)
    rfl (by change loc x = _; simp [loc,ini,root,embedV,Generator.node,x0]; rfl)
    legal (fun _ => rfl) (fun i => by
      change embedV T G (P.pos (z (i+1)).1).1 (P.pos (z (i+1)).1).2.1 = _
      rw [st]
      exact embedNext T G _ _ _ _)
  apply bad
  have fair := P.inf (fun i => (z i).1) d (fun _ h => h) (fun _ => rfl)
  have accept := (Monitor.fair_iff (s := fun i => (P.pos (z i).1).2.2)
    (v := fun i => (P.pos (z i).1).2.1) (u := fun i => P.play (z i).1)
    (d := d) (fun i => congrArg (fun z => z.2.2) (st i))).mp (fun _ => fair false)
  exact (joint_accept T G _ _ _).mpr accept

theorem regular_defense :
    (defenseAut T).accepts G.tree ↔ ∃ k, ¬ T.machine.high G.tree k := by
  rw [defense_iff]
  have correspondence : (jointly T G).test solver = false ↔
      ¬ (game T G.tree).win (game T G.tree).ongoing ([],root T) := by
    refine ⟨test_no_loss T G,fun h => ?_⟩
    apply Bool.eq_false_iff.mpr
    exact fun yes => h (test_yes_win T G yes)
  rw [← correspondence]
  have eq : ((jointly T G).test solver = false) = (Limit.trees.test T (guard G.aut) = true) := by
    exact ((Bool.not_eq_true' _).symm)
  rw [eq,Limit.trees.correct]
  simp only [Dominated,guard_iff,Generator.singleton,forall_eq,forall_const]

end Cost.Prefix.Deactivate
