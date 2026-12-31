import Index.Limit.MMonitor
import Index.Pair.FSolve
import Index.Pair.Positional

/-! A finite Muller game, reduced to a finite parity game on the
product with the completion monitor. Only the decision is computed.
Winning controllers for both answers are supplied as existence proofs. -/
namespace Index.Limit
open Round

namespace Monitor
variable (F : Arena)

def product : Pair.FiniteGame where
  V := F.V × State F
  U := F.U
  D := F.D
  defaultD := F.defaultD
  vertices := F.vertices.prod (states F)
  moves := F.moves
  dirs := F.dirs
  eq := by
    letI := F.eq
    letI := stateEq F
    exact inferInstanceAs (DecidableEq (F.V × State F))
  eqU := F.eqU
  legal a := F.legal a.1
  next a u d := (F.next a.1 u d,step F a.2 (a.1,u,d))
  pr _ a := pr F a.2

theorem solved : (product F).game.Solved (product F).game.ongoing := by
  apply Pair.Game.solved _ _ (fun _ => 2 * (symbols F).elems.length + 2)
  intro v u d _ _ i
  change score F v.2.2 < 2 * (symbols F).elems.length + 2
  have := List.length_filter_le v.2.2 (symbols F).elems
  unfold score; split <;> omega

def test (x : F.V) := (product F).test (x,start F)
theorem test_iff (x : F.V) :
    test F x ↔ (product F).game.win (product F).game.ongoing (x,start F) :=
  (product F).test_iff (solved F) _

variable {F}

theorem fair_iff {s : Nat → State F} {v : Nat → F.V} {u : Nat → F.U} {d : Nat → F.D}
    (run : ∀ i, s (i+1) = step F (s i) (v i,u i,d i)) :
    (product F).game.fair (fun i => (v i,s i)) ↔ F.Accept v u d := by
  classical
  constructor
  · intro fair
    let m : Mask F := fun e => decide (Often (fun i => (v i,u i,d i) = e))
    have mask (e) : m e ↔ Often (fun i => (v i,u i,d i) = e) := by simp [m]
    exact ⟨m,mask,(maxEven_iff (a := fun i => (v i,u i,d i)) run m mask).mp (fair false)⟩
  · rintro ⟨m,mask,acc⟩ _
    exact (maxEven_iff (a := fun i => (v i,u i,d i)) run m mask).mpr acc

private theorem live_listing {X : Type} (xs : Listing X) {live : X → Prop}
    {x : X} (hx : live x) : Nonempty (Listing {a // live a}) := by
  classical
  let pick (a : X) : {a // live a} := if h : live a then ⟨a,h⟩ else ⟨x,hx⟩
  exact ⟨⟨xs.elems.map pick,fun a => List.mem_map.mpr ⟨a.val,xs.covers _,by
    simp [pick,a.property]⟩⟩⟩

theorem yes (F : Arena) (x : F.V) (h : test F x = true) : Nonempty (F.Eve x) := by
  obtain ⟨P⟩ := (product F).policy (fun _ => rfl) _ ((test_iff F x).mp h)
  obtain ⟨live⟩ := live_listing (product F).vertices P.initial
  refine ⟨{
    S := {a // P.live a}
    states := live
    start := ⟨_,P.initial⟩
    pos := fun z => z.val.1
    play := fun z => P.choose z.val z.property
    update := fun z d => ⟨_,P.closed z.val z.property d⟩
    init := rfl
    legal := fun z => P.legal z.val z.property
    step := fun _ _ => rfl
    fair := ?_
  }⟩
  intro z d _ hstep
  have edges (i : Nat) := congrArg Subtype.val (hstep i)
  apply (fair_iff (s := fun i => (z i).val.2) (fun i => congrArg Prod.snd (edges i))).mp
  exact P.fair (fun i => (z i).val) (fun i => (z i).property) d edges

theorem no_size (F : Arena) (x : F.V) (h : test F x = false) :
    ∃ H : F.Adam x, H.states.elems.length = (states F).elems.length := by
  obtain ⟨A⟩ := solved F
  let ans (s : State F) (v : F.V) (u : F.U) := A.reply (v,s) u
  refine ⟨{
    S := State F
    states := states F
    start := start F
    reply := ans
    update := fun s v u => step F s (v,u,ans s v u)
    unfair := ?_
  },rfl⟩
  intro s v u init root legal run path acc
  have lose : ¬ (product F).game.win (product F).game.ongoing (x,start F) := by
    rw [← test_iff,h]
    simp
  apply A.inf (fun i => (v i,s i)) u (by rw [root,init]; exact lose)
    legal (fun _ bad => bad) (fun i => Prod.ext (path i) (run i))
  exact (fair_iff (s := s) (v := v) (u := u) (d := fun i => ans (s i) (v i) (u i)) run).mpr acc

theorem no (F : Arena) (x : F.V) (h : test F x = false) : Nonempty (F.Adam x) :=
  ⟨(no_size F x h).choose⟩

end Monitor

def solver : Solver where
  test := Monitor.test
  yes := Monitor.yes
  no := Monitor.no

end Index.Limit
