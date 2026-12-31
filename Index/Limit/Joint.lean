import Index.Limit.Task

/-! Synchronize an S tree run and a B tree run on a common tree.
The label, the S move and both B successors belong to a single
choice, preceding the direction. -/
namespace Index.Limit
open Factor

variable {l : Nat} (T : TreeTable l) (B : BTree l)

def joint : Task where
  V := Fin T.states × B.skeleton.Q
  U := Fin l × Fin T.moves × B.skeleton.Q × B.skeleton.Q
  vertices := .prod (.fin _) (.fin _)
  moves := .prod (.fin _) (.prod (.fin _) (.prod (.fin _) (.fin _)))
  eq := inferInstance
  eqU := inferInstance
  ns := T.counters
  nb := B.counters
  initial v := decide (v.1 = T.start) && B.skeleton.initial v.2
  legal v u := (T.legal v.1 u.1 u.2.1 false && T.legal v.1 u.1 u.2.1 true) &&
    B.skeleton.delta u.1 v.2 u.2.2.1 u.2.2.2
  next v u d := (T.next v.1 u.1 u.2.1 d, if d then u.2.2.2 else u.2.2.1)
  sp v u d := T.priority v.1 u.1 u.2.1 d
  bp v _ _ := B.skeleton.priority v.2
  sop v u d := T.action v.1 u.1 u.2.1 d
  bop v u d := B.action u.1 v.2 u.2.2.1 u.2.2.2 d

namespace Joint
variable (t : InputTree l) (u : Addr → Fin T.moves)

private def backwards : Addr → Fin T.states
  | [] => T.start
  | d :: a => T.next (backwards a) (t a.reverse) (u a.reverse) d

private def state (a : Addr) := backwards T t u a.reverse

private theorem child (a : Addr) (d : Bool) :
    state T t u (a++[d]) = T.next (state T t u a) (t a) (u a) d := by
  simp [state,backwards,List.reverse_append]

private theorem ray (q : Addr → Fin T.states) (init : q [] = T.start)
    (step : ∀ a d, q (a++[d]) = T.next (q a) (t a) (u a) d)
    (δ : Word.Ray) (n : Nat) :
    T.machine.rayState t u δ n = q (Odd.pref δ n) := by
  induction n with
  | zero => exact init.symm
  | succ n ih =>
    erw [STree.rayState, ih, Odd.pref_succ, step]
    rfl

private theorem edge (a : Addr) (d : Bool) :
    ∃ δ : Word.Ray, Odd.pref δ a.length = a ∧ δ a.length = d := by
  let δ : Word.Ray := fun i => a[i]?.getD d
  refine ⟨δ,?_,by simp [δ]⟩
  apply List.ext_getElem (by simp [Odd.pref])
  intro i _ hi
  simp [Odd.pref,δ,List.getElem?_eq_getElem hi]

private theorem legal (k : Nat) (ok : ∀ δ, T.machine.rayHigh t u δ k)
    (a : Addr) (d : Bool) : T.legal (state T t u a) (t a) (u a) d = true := by
  obtain ⟨δ,ha,hd⟩ := edge a d
  have leg := (ok δ).1 a.length
  rw [ray T t u (state T t u) rfl (child T t u), ha, hd] at leg
  exact leg

theorem combine (b k : Nat) (low : B.low t b) (high : T.machine.high t k) :
    ∃ x, (joint T B).initial x ∧ (joint T B).Witness x b k := by
  obtain ⟨ρ,⟨⟨init,trans⟩,par⟩,counter⟩ := low
  obtain ⟨m,ok⟩ := high
  let v : Addr → (joint T B).V := fun a => (state T t m a,ρ a)
  let w : Addr → (joint T B).U := fun a =>
    (t a,m a,ρ (a++[false]),ρ (a++[true]))
  refine ⟨v [],Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,init⟩,v,w,rfl,?_,?_,?_⟩
  · intro a
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨legal T t m k ok a false, legal T t m k ok a true⟩,trans a⟩
  · intro a d
    exact Prod.ext (child T t m a d) (by cases d <;> rfl)
  · intro δ
    have H := ok δ
    dsimp only [STree.rayHigh] at H
    simp only [ray T t m (state T t m) rfl (child T t m)] at H
    exact ⟨H.2.1,par δ,H.2.2,counter δ⟩

theorem project_moves (b k : Nat) (x : (joint T B).V)
    (v : Addr → (joint T B).V) (w : Addr → (joint T B).U)
    (init : (joint T B).initial x)
    (W : (joint T B).Realizes x b k v w) :
    B.low (fun a => (w a).1) b ∧ T.machine.high (fun a => (w a).1) k := by
  obtain ⟨rfl,ok,step,pass⟩ := W
  let t : InputTree l := fun a => (w a).1
  let m : Addr → Fin T.moves := fun a => (w a).2.1
  let q : Addr → Fin T.states := fun a => (v a).1
  let ρ : B.skeleton.Assignment := fun a => (v a).2
  have ini : q [] = T.start ∧ B.skeleton.initial (ρ []) = true := by
    obtain ⟨s0,b0⟩ := Bool.and_eq_true_iff.mp init
    exact ⟨of_decide_eq_true s0,b0⟩
  have tr (a : Addr) :
      (T.legal (q a) (t a) (m a) false = true ∧ T.legal (q a) (t a) (m a) true = true) ∧
      B.skeleton.delta (t a) (ρ a) (w a).2.2.1 (w a).2.2.2 = true := by
    obtain ⟨s,b⟩ := Bool.and_eq_true_iff.mp (ok a)
    exact ⟨Bool.and_eq_true_iff.mp s,b⟩
  have next (a : Addr) (d : Bool) : q (a++[d]) = T.next (q a) (t a) (m a) d :=
    congrArg Prod.fst (step a d)
  have left (a : Addr) : ρ (a++[false]) = (w a).2.2.1 :=
    congrArg Prod.snd (step a false)
  have right (a : Addr) : ρ (a++[true]) = (w a).2.2.2 :=
    congrArg Prod.snd (step a true)
  change B.low t b ∧ T.machine.high t k
  refine ⟨⟨ρ,⟨⟨ini.2,?_⟩,fun δ => (pass δ).2.1⟩,?_⟩,m,?_⟩
  · intro a
    rw [left,right]
    exact (tr a).2
  · intro δ c n
    simp only [left,right]
    exact (pass δ).2.2.2 c n
  · intro δ
    dsimp only [STree.rayHigh]
    simp only [ray T t m q ini.1 next]
    refine ⟨?_,(pass δ).1,(pass δ).2.2.1⟩
    intro i
    cases δ i
    · exact (tr _).1.1
    · exact (tr _).1.2

end Joint

/-- The synchronized task keeps the exact bounds, including the B
counter obligations for transitions with distinct successor states. -/
theorem joint_iff : (joint T B).unbounded ↔ ¬ Dominated T.machine B := by
  constructor
  · rintro ⟨b,unbounded⟩ dom
    obtain ⟨k,bounded⟩ := dom b
    obtain ⟨x,ini,W⟩ := unbounded k
    obtain ⟨v,w,run⟩ := W
    obtain ⟨low,high⟩ := Joint.project_moves T B b k x v w ini run
    exact bounded _ low high
  · intro no
    obtain ⟨b,fail⟩ := Classical.not_forall.mp no
    refine ⟨b,fun k => ?_⟩
    apply Classical.byContradiction
    intro bounded
    exact fail ⟨k,fun t low high => bounded (Joint.combine T B t b k low high)⟩

end Index.Limit
