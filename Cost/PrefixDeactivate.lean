import Cost.PrefixPathTest

namespace Cost.Prefix.Deactivate
open Index Index.Factor
open Index.Factor.Odd (pref)
open Index.Limit

variable {l : Nat} (T : TreeTable l)

/-- Deactivation task whose move records the visible letter and the
whole S-transition. The unfolded game enforces the actual letter. -/
def task : Task where
  V := Fin T.states
  U := Fin l × Fin T.moves
  vertices := .fin _
  moves := .prod (.fin _) (.fin _)
  eq := inferInstance
  eqU := inferInstance
  ns := T.counters
  nb := 0
  initial q := decide (q = T.start)
  legal q u := T.legal q u.1 u.2 false && T.legal q u.1 u.2 true
  next q u d := T.next q u.1 u.2 d
  sp q u d := T.priority q u.1 u.2 d
  bp _ _ _ := 0
  sop q u d c := T.action q u.1 u.2 d c
  bop _ _ _ c := Fin.elim0 c

abbrev Memory := Monitor.State (task T).arena
abbrev Q := (task T).State × Memory T
abbrev U := (task T).U
abbrev D := (task T).Response

def qs : Listing (Q T) := (task T).vertices'.prod (Monitor.states (task T).arena)

def eqQ : DecidableEq (Q T) :=
  letI : DecidableEq ((task T).Mask) := Listing.decFunc (.fin _)
  letI := Monitor.stateEq (task T).arena
  inferInstanceAs (DecidableEq ((Fin T.states × (task T).Mask) × Memory T))

def root : Q T := ((task T).beginAt T.start,Monitor.start (task T).arena)

def next (q : Q T) (u : U T) (d : D T) : Q T :=
  ((task T).move q.1 u d,Monitor.step (task T).arena q.2 (q.1,u,d))

def priority (q : Q T) : Nat := Monitor.pr (task T).arena q.2

abbrev game (t : InputTree l) : Pair.Game where
  V := Addr × Q T
  U := U T
  D := D T
  defaultD := (task T).arena.defaultD
  legal v u := u.1 = t v.1 ∧ (task T).can v.2.1 u
  next v u d := (v.1++[d.1],next T v.2 u d)
  pr _ v := priority T v.2

theorem solved (t : InputTree l) : (game T t).Solved (game T t).ongoing := by
  apply Pair.Game.solved _ _ (fun _ => 2 * (Monitor.symbols (task T).arena).elems.length + 2)
  intro v u d _ _ i
  change Monitor.score (task T).arena v.2.2.2 < 2 * (Monitor.symbols (task T).arena).elems.length + 2
  have := List.length_filter_le v.2.2.2 (Monitor.symbols (task T).arena).elems
  unfold Monitor.score
  split <;> omega

abbrev ReplyRow := Q T → U T → D T

def rowListing : Listing (ReplyRow T) :=
  letI := (task T).eqU
  letI := eqQ T
  (qs T).func ((task T).moves.func (task T).replies)

def alphabet : Listing (Fin l × ReplyRow T) := (Listing.fin l).prod (rowListing T)

abbrev badPath : PathTest (alphabet T).elems.length :=
  letI := eqQ T
  { Q := Q T
    states := qs T
    eq := eqQ T
    initial := fun q => decide (q = root T)
    priority := priority T
    edge := fun k q dir q' =>
      let (a,R) := (alphabet T).read k
      (task T).moves.elems.any (fun u =>
        let reply := R q u
        decide (u.1 = a) && (task T).can q.1 u &&
          decide (reply.1 = dir) && decide (q' = next T q u reply)) }

theorem badEdge_iff (k : (alphabet T).Id) (q q' : Q T) (dir : Bool) :
    (badPath T).edge k q dir q' ↔ ∃ u : U T, u.1 = ((alphabet T).read k).1 ∧
      (task T).can q.1 u ∧ (((alphabet T).read k).2 q u).1 = dir ∧
        q' = next T q u (((alphabet T).read k).2 q u) := by
  change ((task T).moves.elems.any _) = true ↔ _
  rw [List.any_eq_true]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨u,_,⟨⟨⟨a,b⟩,c⟩,d⟩⟩
    exact ⟨u,a,b,c,d⟩
  · rintro ⟨u,a,b,c,d⟩
    exact ⟨u,(task T).moves.covers _,⟨⟨a,b⟩,c⟩,d⟩

theorem badInitial_iff (q : Q T) : (badPath T).initial q ↔ q = root T := by
  simp

def defenseAut : Aut l :=
  projectAut (guidableComplement.build (badPath T).automaton)
    (fun a b => decide (a = ((alphabet T).read b).1))

theorem defense_iff (t : InputTree l) :
    (defenseAut T).accepts t ↔ ¬ (game T t).win (game T t).ongoing ([],root T) := by
  rw [defenseAut,projectAut_iff]
  simp only [decide_eq_true_eq,guidableComplement.correct,PathTest.automaton_iff]
  constructor
  · rintro ⟨s,visible,nopath⟩ ⟨P,x,ini⟩
    let response (p : P.S) := ((alphabet T).read (s (P.pos p).1)).2 (P.pos p).2 (P.play p)
    let run : Nat → P.S := Nat.rec x (fun _ p => P.update p (response p))
    let δ i := (response (run i)).1
    let q i := (P.pos (run i)).2
    have path (i) : P.pos (run (i+1)) = (game T t).next (P.pos (run i)) (P.play (run i)) (response (run i)) :=
      P.step _ _ (fun h => h)
    have addr (i) : (P.pos (run i)).1 = pref δ i := by
      induction i with
      | zero => exact congrArg Prod.fst ini
      | succ i ih =>
        rw [path,Odd.pref_succ]
        exact congrArg (fun a => a++[δ i]) ih
    apply nopath
    refine ⟨δ,q,(badInitial_iff T _).mpr (congrArg Prod.snd ini),fun i => ?_,?_⟩
    · apply (badEdge_iff T _ _ _ _).mpr
      have leg := P.legal (run i)
      have proj := congrArg Prod.snd (path i)
      rw [← addr i]
      exact ⟨P.play (run i),leg.1.trans (visible _),leg.2,rfl,proj⟩
    · exact P.inf run (fun i => response (run i)) (fun _ h => h) (fun _ => rfl) false
  · intro noWin
    obtain ⟨defense⟩ := solved T t
    have table (a : Addr) : ∃ k : (alphabet T).Id,
        (alphabet T).read k = (t a,fun q u => defense.reply (a,q) u) := (alphabet T).onto _
    obtain ⟨s,code⟩ := Classical.axiomOfChoice table
    refine ⟨s,fun a => (congrArg Prod.fst (code a)).symm,?_⟩
    rintro ⟨δ,q,initial,step,fair⟩
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun i => (badEdge_iff T _ _ _ _).mp (step i))
    let v i := (pref δ i,q i)
    apply defense.inf v u
    · change ¬ (game T t).win (game T t).ongoing ([],q 0)
      rw [(badInitial_iff T _).mp initial]
      exact noWin
    · intro i
      have h := hu i
      rw [code] at h
      exact ⟨h.1,h.2.1⟩
    · exact fun _ h => h
    · intro i
      have h := hu i
      rw [code] at h
      refine Prod.ext ?_ h.2.2.2
      change pref δ (i+1) = pref δ i ++ [(defense.reply (v i) (u i)).1]
      rw [Odd.pref_succ, h.2.2.1]
    · exact fun _ => fair

end Cost.Prefix.Deactivate
