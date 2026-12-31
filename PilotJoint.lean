import PilotTask

/-! The two cost automata are supplied as nested tables over the
same alphabet. The input does not contain any game vertices or
synchronized transitions. Only valid codes are considered. -/
namespace Pilot.Tree.Joint
open Index Index.Limit
open Pilot.Games (Presents finRange_vals)

structure Instance : Type 1 where
  l : Nat
  T : TreeTable l
  B : BTree l

def vertex (i : Instance) (v : (joint i.T i.B).V) :=
  pair v.1.val v.2.val

def move (i : Instance) (u : (joint i.T i.B).U) :=
  pair u.1.val (pair u.2.1.val (pair u.2.2.1.val u.2.2.2.val))

def vec {k : Nat} (f : Fin k → Nat) := array id f
def dir (f : Bool → Nat) := pack [f false, f true]

theorem vec_get {k : Nat} (f : Fin k → Nat) (i : Fin k) :
    priority (vec f) i.val = f i := array_read id f i

theorem dir_get (f : Bool → Nat) (i : Bool) :
    priority (dir f) i.toNat = f i := by
  unfold dir
  cases i <;> rw [priority_eq _ _ (by simp)] <;> rfl

/-- Dimensions, initial conditions, legal transitions, successors,
priorities and counter operations, in the argument order of each table. -/
def column (i : Instance) : Nat → Nat
 | 0 => i.l
 | 1 => i.T.states
 | 2 => i.T.moves
 | 3 => i.T.counters
 | 4 => i.B.skeleton.states
 | 5 => i.B.counters
 | 6 => i.T.start.val
 | 7 => vec fun q => (i.B.skeleton.initial q).toNat
 | 8 => vec fun q => vec fun a => vec fun m => dir fun r => (i.T.legal q a m r).toNat
 | 9 => vec fun a => vec fun q => vec fun l => vec fun r => (i.B.skeleton.delta a q l r).toNat
 | 10 => vec fun q => vec fun a => vec fun m => dir fun r => (i.T.next q a m r).val
 | 11 => vec fun q => vec fun a => vec fun m => dir fun r => i.T.priority q a m r
 | 12 => vec i.B.skeleton.priority
 | 13 => vec fun q => vec fun a => vec fun m => dir fun r => vec fun c =>
    sName (i.T.action q a m r c)
 | _ => vec fun a => vec fun q => vec fun l => vec fun r => dir fun d => vec fun c =>
    bName (i.B.action a q l r d c)

def code (i : Instance) := pack ((List.range 15).map (column i))
def single (i : Instance) : Store := fun _ => code i

variable {X : Type 1} {e : X → Store} {n : Nat}

theorem finite {f : X → Nat} (h : Builds e n f) :
    Presents e n (fun x => Listing.fin (f x)) (fun _ => Fin.val) := by
  refine ⟨fun _ _ _ a => Fin.ext a,?_⟩
  simp only [Games.row,Listing.fin,finRange_vals]
  exact Games.range h

private theorem get (g : X → Instance) (h : Builds e n (fun x => code (g x)))
    (i : Nat) (hi : i < 15) : Builds e n (fun x => column (g x) i) := by
  apply (h.atIndex (constant i)).congr
  intro x
  unfold code
  rw [priority_eq _ _ (by simpa using hi),List.getElem_map,List.getElem_range]

theorem prepare (g : X → Instance) (h : Builds e n (fun x => code (g x))) :
    Input e n (fun x => joint (g x).T (g x).B)
      (fun x => vertex (g x)) (fun x => move (g x)) := by
  have col := get g h
  have b := finite (col 4 (by decide))
  constructor
  · exact (finite (col 1 (by decide))).prod b
  · exact (finite (col 0 (by decide))).prod ((finite (col 2 (by decide))).prod (b.prod b))
  · exact col 3 (by decide)
  · exact col 5 (by decide)
  · intro Y d m p z v hv
    have q := hv.head.equal (z (col 6 (by decide)))
    have t := (z (col 7 (by decide))).atIndex hv.tail
    simp only [column,vertex,head,tail,select_pair,vec_get] at q t
    apply Tests.both _ t
    exact q.congr (by intro y; simp [Fin.ext_iff])
  · intro Y d m p z v u hv hu
    have both (r : Bool) :=
      ((((z (col 8 (by decide))).atIndex hv.head).atIndex hu.head).atIndex
        hu.tail.head).atIndex (constant r.toNat)
    have step := ((((z (col 9 (by decide))).atIndex hu.head).atIndex hv.tail).atIndex
      hu.tail.tail.head).atIndex hu.tail.tail.tail
    simp only [column,vertex,move,head,tail,select_pair,vec_get,dir_get] at both step
    exact Tests.both (Tests.both (both false) (both true)) step
  · intro Y d m p z v u r hv hu hr
    have next := ((((z (col 10 (by decide))).atIndex hv.head).atIndex hu.head).atIndex
      hu.tail.head).atIndex hr
    have right := (hr.ite (constant 1) hu.tail.tail.tail).add
      (hr.ite (constant 0) hu.tail.tail.head)
    simp only [column,vertex,move,head,tail,select_pair,vec_get,dir_get] at next right
    apply Builds.pair next
    exact right.congr (by intro y; cases r y <;> simp [joint])
  · intro Y d m p z v u r hv hu hr
    have pr := ((((z (col 11 (by decide))).atIndex hv.head).atIndex hu.head).atIndex
      hu.tail.head).atIndex hr
    simp only [column,vertex,move,head,tail,select_pair,vec_get,dir_get] at pr
    exact pr
  · intro Y d m p z v u r hv hu hr
    have pr := (z (col 12 (by decide))).atIndex hv.tail
    simp only [column,vertex,tail,select_pair,vec_get] at pr
    exact pr
  · intro Y d m p z v u r c hv hu hr hc
    have op := (((((z (col 13 (by decide))).atIndex hv.head).atIndex hu.head).atIndex
      hu.tail.head).atIndex hr).atIndex hc
    simp only [column,vertex,move,head,tail,select_pair,vec_get,dir_get] at op
    exact op.congr (by intro y; exact vec_get _ (c y))
  · intro Y d m p z v u r c hv hu hr hc
    have op := ((((((z (col 14 (by decide))).atIndex hu.head).atIndex hv.tail).atIndex
      hu.tail.tail.head).atIndex hu.tail.tail.tail).atIndex hr).atIndex hc
    simp only [column,vertex,move,head,tail,select_pair,vec_get,dir_get] at op
    exact op.congr (by intro y; exact vec_get _ (c y))

theorem ready : Input single 1 (fun i => joint i.T i.B) vertex move :=
  prepare id (proj (e := single) (i := 0) (by decide : 0 < 1))

end Pilot.Tree.Joint

#print axioms Pilot.Tree.Joint.prepare
#print axioms Pilot.Tree.Joint.ready

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Tree.Joint.prepare, ``Pilot.Tree.Joint.ready] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
