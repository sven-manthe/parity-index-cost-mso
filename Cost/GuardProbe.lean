import Cost.ProjectionArena

/-! Compile a deterministic Büchi path test into a private game.
Both copies follow the direction on the joint letter. The main copy
can spawn a challenge at every step. Once challenged, a thread must
see a hit in finite time. This permits testing Büchi with only the
co-Büchi condition on resets and no payments. -/
namespace Cost.Projection.Guard
open Index Index.Round Index.Factor

structure Probe (L : Type) where
  Q : Type
  states : Listing Q
  eq : DecidableEq Q
  init : Q
  dir : L → Bool
  next : Q → L → Q
  hit : Q → L → Bool

namespace Probe
variable {L : Type} (P : Probe L) (t : List Bool → L)

def walk : Nat → List Bool
  | 0 => []
  | i+1 => walk i ++ [P.dir (t (walk i))]

def input (i : Nat) := t (P.walk t i)

def run : Nat → P.Q
  | 0 => P.init
  | i+1 => P.next (run i) (P.input t i)

def seen (i : Nat) := P.hit (P.run t i) (P.input t i)

def token (q : P.Q) (x : L) (z : Bool) : Bool × (Bool × P.Q) × Op :=
  (P.dir x,(z,P.next q x),if z then .reset else .skip)

abbrev arena : Arena L where
  Q := Bool × P.Q
  M := Bool
  states := Listing.bool.prod P.states
  moves := .bool
  eqQ := by letI := P.eq; exact inferInstance
  eqM := inferInstance
  start := (false,P.init)
  enabled _ _ _ := true
  offered x q _ r :=
    letI := P.eq
    decide ((q.1 = true → P.hit q.2 x = false ∧ r.2.1.1 = true) ∧ r = P.token q.2 x r.2.1.1)

def vertex (i : Nat) (z : Bool) : P.arena.Vertex := ((P.walk t i,z,P.run t i),z.toNat)
def reply (i : Nat) (z : Bool) : P.arena.Reply := P.token (P.run t i) (P.input t i) z

theorem advance (i : Nat) (z z' : Bool) :
    P.vertex t (i+1) z' = P.arena.advance (P.vertex t i z) (P.reply t i z') := by
  refine Prod.ext rfl ?_
  change z'.toNat = (if z' then Op.reset else Op.skip).pack z.toNat
  cases z <;> cases z' <;> decide

theorem offer (i : Nat) (z z' m : Bool)
    (ok : z = true → P.seen t i = false ∧ z' = true) :
    P.arena.offered (t (P.vertex t i z).1.1) (P.vertex t i z).1.2 m (P.reply t i z') = true := by
  letI := P.eq
  exact decide_eq_true ⟨ok,rfl⟩

theorem accepts (frequent : Often (fun i => P.seen t i = true)) :
    Nonempty (P.arena.Plan t 0) := by
  letI := P.eq
  let S := Nat × Bool
  let f (s : S) (r : P.arena.Reply) : S := (s.1+1,r.2.1.1)
  refine ⟨⟨S,fun s => P.vertex t s.1 s.2,fun _ => false,f,(0,false),rfl,?_,?_,?_⟩⟩
  · rintro ⟨i,z⟩
    refine ⟨?_,rfl⟩; change z.toNat / 2 ≤ 0; cases z <;> decide
  · intro s r ok
    have eq : r = P.reply t s.1 r.2.1.1 := (of_decide_eq_true ok).2
    exact (P.advance t s.1 s.2 r.2.1.1).trans (congrArg (P.arena.advance _) eq.symm)
  · intro s r valid next
    have live (i) (hz : (s i).2 = true) :
        P.seen t (s i).1 = false ∧ (s (i+1)).2 = true := by
      rw [next i]
      exact (of_decide_eq_true (valid i)).1 hz
    have stay (i) : (s i).2 = false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      have all (j) : (s (i+j)).2 = true ∧ (s (i+j)).1 = (s i).1 + j := by
        induction j with
        | zero => exact ⟨hz,rfl⟩
        | succ j ih =>
          rw [← Nat.add_assoc]
          refine ⟨(live _ ih.1).2,?_⟩
          rw [next]
          exact congrArg Nat.succ ih.2
      obtain ⟨k,le,yes⟩ := frequent (s i).1
      obtain ⟨j,rfl⟩ : ∃ j, k = (s i).1+j := ⟨k-(s i).1,by omega⟩
      rw [← (all j).2,(live _ (all j).1).1] at yes
      contradiction
    have zero (i) : (P.vertex t (s i).1 (s i).2).2 % 2 = 0 := by rw [stay]; rfl
    exact ⟨0,rfl,fun i => ⟨i,Nat.le_refl _,zero i⟩,0,fun i _ => Nat.le_of_eq (zero i)⟩

theorem frequent {b : Nat} (win : P.arena.Plan t b) : Often (fun i => P.seen t i = true) := by
  intro n
  apply Classical.byContradiction
  intro no
  obtain ⟨s,atN⟩ := Arena.Plan.follow P.arena win
    (fun i => P.vertex t i false) (fun i => P.reply t i false) win.start (n := n)
    (fun i _ => P.advance t i false false)
    (fun i _ m _ => P.offer t i _ _ m (fun h => by contradiction))
  have ok : P.arena.offered (t (win.pos s).1.1) (win.pos s).1.2 (win.play s)
      (P.reply t n true) = true := by
    rw [atN]
    exact P.offer t n false true _ (fun h => by contradiction)
  have st : win.pos (win.update s (P.reply t n true)) = P.vertex t (n+1) true := by
    rw [win.step _ _ ok,atN,advance]
  have par := Arena.Plan.follow_infinite P.arena win
    (fun i => P.vertex t (n+1+i) true) (fun i => P.reply t (n+1+i) true) st
    (fun i => P.advance t (n+1+i) true true)
    (fun i m _ => P.offer t _ true true m fun _ =>
      ⟨Bool.eq_false_iff.mpr (fun bad => no ⟨_,by omega,bad⟩),rfl⟩)
  obtain ⟨e,ev,often,_⟩ := par
  obtain ⟨j,_,hit⟩ := often 0
  change 1 = e at hit
  rw [← hit] at ev
  contradiction

end Probe
end Cost.Projection.Guard
