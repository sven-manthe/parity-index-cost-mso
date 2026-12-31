import Index.Network

/-! Local responses. Choose a real reply even at overflow. In the
nonoverflow case preserve the slot edge and the exact lower reply. -/
namespace Index.HitGame.Section.Network
open Factor Factor.Optimized Selection Ranks Classical
noncomputable section

variable {G : Game} {K d h b m : Nat} {t : Tree G} (N : Network t b h m K d)

def keep (c : Config G K d) (a : Offer G) (q : Pos G) (y : Occ G K d) :=
  ¬top a ∧ N.exactAt q y ∧ idOf t b (N.send q y).cfg = idOf t b c

structure Handoff (p : Pos G) (i : Label G m) (a : Offer G) (r : Reply G)
    (q : Pos G) (k : Label G m) (y : Occ G K d) (j : Fin m) : Prop where
  input : N.layout.inputs q.1 y
  parent : y.parent = some (N.node p i)
  pos : y.cfg.pos = q
  raw : y.cfg.raw.val = price t (N.cfg p i) a
  pending : y.cfg.pending = HitGame.after t (N.cfg p i) a
  blank : ¬top a →
    y.cfg.raw = (N.cfg p i).raw ∧
    y.cfg = advance t (N.cfg p i).raw (N.cfg p i).pos (N.cfg p i).pending a r ∧
    N.lower.answer (N.cfg p i) (N.mem p i) a = some (r,j)
  later : top a → (arena t b K d h).lt ((arena t b K d h).stamp y) ((arena t b K d h).stamp (N.node p i))
  live : N.live q k
  dest : N.node q k = N.send q y
  policy : N.mem q k = if N.keep (N.cfg p i) a q y then j else N.lower.initial (N.node q k).cfg

def Spec (p : Pos G) (i : Label G m) (a : Offer G) (out : Reply G × Label G m) :=
  listed t p a out.1 ∧ (N.live p i → price t (N.cfg p i) a < K^d →
    ∃ y j, N.Handoff p i a out.1 (nextPos t p a out.1) out.2 y j)

variable {p q : Pos G} {i k : Label G m} {a : Offer G} {r : Reply G}

theorem assign (l : N.live p i) (hr : listed t p a r)
    (y : Occ G K d) (j : Fin m)
    (eligibleY : eligible t b h (nextPos t p a r).1 y)
    (parent : y.parent = some (N.node p i))
    (pos : y.cfg.pos = nextPos t p a r)
    (raw : y.cfg.raw.val = price t (N.cfg p i) a)
    (pending : y.cfg.pending = HitGame.after t (N.cfg p i) a)
    (blank : ¬top a →
      y.cfg.raw = (N.cfg p i).raw ∧
      y.cfg = advance t (N.cfg p i).raw (N.cfg p i).pos (N.cfg p i).pending a r ∧
      N.lower.answer (N.cfg p i) (N.mem p i) a = some (r,j))
    (later : top a → (arena t b K d h).lt ((arena t b K d h).stamp y) ((arena t b K d h).stamp (N.node p i))) :
    ∃ out, N.Spec p i a out := by
  let q := nextPos t p a r
  have input : N.layout.inputs q.1 y := by
    refine ⟨eligibleY,?_⟩
    intro x e
    have eq : x = N.node p i := Option.some.inj (e.symm.trans parent)
    rw [eq]
    unfold q nextPos
    dsimp only
    rw [Layout.prev_child]
    exact l.1
  let j' := if N.keep (N.cfg p i) a q y then j else N.lower.initial (N.send q y).cfg
  obtain ⟨live,dest,mem⟩ := N.receive (p := q) input pos j'
  refine ⟨(r,N.encode q y input j'),hr,fun _ _ =>
    ⟨y,j,input,parent,pos,raw,pending,blank,later,live,dest,?_⟩⟩
  rw [dest]
  exact mem

theorem exists_spec (en : enabled t p a) (possible : ∃ r, listed t p a r) (i : Label G m) :
    ∃ out, N.Spec p i a out := by
  by_cases useful : N.live p i ∧ price t (N.cfg p i) a < K^d
  case neg =>
    obtain ⟨r,hr⟩ := possible
    exact ⟨(r,i),hr,fun l lt => (useful ⟨l,lt⟩).elim⟩
  obtain ⟨l,lt⟩ := useful
  have pos := l.2
  have rk := N.ranked_at l
  have en' : enabled t (N.cfg p i).pos a := by rwa [pos]
  by_cases hit : top a
  · obtain ⟨r,hr,succ⟩ := hit_reply rk a en' hit
    rw [price,ite_eq_left hit] at lt
    obtain ⟨rankedY,earlier⟩ := succ lt
    let c : Config G K d := ⟨nextPos t (N.cfg p i).pos a r,none,⟨_,lt⟩⟩
    have ok := eligible_hit (x := N.node p i) (c := c) h rankedY earlier
    have eq : c.pos = nextPos t p a r := by unfold c; dsimp; rw [pos]
    rw [eq] at ok
    rw [pos] at hr
    exact N.assign l hr (.child (N.node p i) c true) (N.mem p i) ok rfl eq
      (by rw [price,ite_eq_left hit]; rfl) (by rw [HitGame.after,ite_eq_left hit]; rfl)
      (fun no => (no hit).elim) (fun _ => stamp_hit h _ _ earlier)
  · obtain ⟨r,j,hr,ret,eq⟩ := N.lower.reply N.even rk (N.mem p i) en' hit
    let c := advance t (N.cfg p i).raw (N.cfg p i).pos (N.cfg p i).pending a r
    have ok := eligible_blank (x := N.node p i) (c := c) h rfl ret
    have dest : c.pos = nextPos t p a r := by unfold c advance; dsimp; rw [pos]
    rw [dest] at ok
    rw [pos] at hr
    exact N.assign l hr (.child (N.node p i) c false) j ok rfl dest
      (by rw [price,ite_eq_right hit]; rfl) (by rw [HitGame.after,ite_eq_right hit]; rfl)
      (fun _ => ⟨rfl,rfl,eq⟩) (fun yes => (hit yes).elim)

def table : Table G (slots (count G)*m) := fun p i a =>
  if ok : ∃ out, N.Spec p i a out then some (choose ok) else none

theorem legal : Legal t N.table := by
  intro p i a en possible
  have ok := N.exists_spec en possible i
  exact ⟨_,_,(choose_spec ok).1,by rw [table,dite_eq_left ok]⟩

theorem handoff {z : Step G} (e : Run.Edge t N.table z i q k)
    (l : N.live z.1 i) (lt : price t (N.cfg z.1 i) z.2.1 < K^d) :
    ∃ y j, N.Handoff z.1 i z.2.1 z.2.2 q k y j := by
  have ans := e.answer
  have ok := N.exists_spec e.enabled ⟨_,e.listed⟩ i
  rw [table,dite_eq_left ok] at ans
  have s := choose_spec ok
  rw [Option.some.inj ans] at s
  rw [← e.dest]
  exact s.2 l lt

theorem replay (p : Pos G) (bad : ¬EveWins t p b) :
    Replay t N.table p (N.init p) h K d (2*count G*h) b N.cfg N.live := by
  obtain ⟨l,u,r,_⟩ := N.start p bad
  refine ⟨l,u,r,fun _ _ hp => hp.2,fun _ _ hp => N.ranked_at hp,?_⟩
  intro z i q k e here finite
  obtain ⟨y,j,H⟩ := N.handoff e here finite
  refine ⟨H.live,?_⟩
  have cfgEq : N.cfg q k = (N.send q y).cfg := congrArg Occ.cfg H.dest
  rw [cfgEq]
  refine ⟨(N.preserves (p := q) H.input).2.trans H.pending,?_⟩
  rw [← H.raw]
  exact N.routes (p := q) H.input

end
end Index.HitGame.Section.Network
