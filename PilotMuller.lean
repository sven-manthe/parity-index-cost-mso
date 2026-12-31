import PilotMonitor

/-! A single deterministic machine for finite Muller games. The input
contains the original arena and its start, with one bit of the winning
condition per mask. No part of the strategy or monitor is supplied. -/
namespace Pilot.Games.Muller
open Index Index.Limit Index.Limit.Monitor

variable (F : Arena)
local instance : DecidableEq F.V := F.eq
local instance : DecidableEq F.U := F.eqU
local instance : DecidableEq F.D := F.eqD
local instance : DecidableEq (Mask F) := (symbols F).decFunc

abbrev position := number F.vertices
abbrev choice := number F.moves
abbrev direction := number F.dirs

def data (x : F.V) : Store
  | 0 => row F.vertices (position F)
  | 1 => row F.moves (choice F)
  | 2 => row F.dirs (direction F)
  | 3 => row F.vertices fun v => row F.moves fun u => (F.legal v u).toNat
  | 4 => row F.vertices fun v => row F.moves fun u => row F.dirs fun d => position F (F.next v u d)
  | 5 => row (masks F) fun z => (F.acc z).toNat
  | _ => position F x

abbrev Game := Σ F : Arena, F.V

def input (x : Game) : Store := fun _ => pack ((List.range 7).map (data x.1 x.2))

theorem column (i : Nat) (h : i < 7) : Builds input 1 (fun x => data x.1 x.2 i) := by
  apply ((proj (e := input) (i := 0) (by decide : 0 < 1)).atIndex (constant i)).congr
  intro x
  unfold input
  rw [priority_eq _ _ (by simpa using h),List.getElem_map,List.getElem_range]

theorem solve : Computes input 1 (fun x => (Monitor.test x.1 x.2).toNat) := by
  have vs : Presents input 1 (fun x => x.1.vertices) (fun x => position x.1) :=
    ⟨fun _ _ _ => (number_eq ..).mp,column 0 (by decide)⟩
  have us : Presents input 1 (fun x => x.1.moves) (fun x => choice x.1) :=
    ⟨fun _ _ _ => (number_eq ..).mp,column 1 (by decide)⟩
  have ds : Presents input 1 (fun x => x.1.dirs) (fun x => direction x.1) :=
    ⟨fun _ _ _ => (number_eq ..).mp,column 2 (by decide)⟩
  apply Builds.machine
  refine muller Sigma.fst vs us ds ?_ ?_ ?_ Sigma.snd (column 6 (by decide))
  · intro Y d m p h v u i j
    apply (((h (column 3 (by decide))).atIndex i).atIndex j).congr
    intro y
    simp only [data,position,choice,read_row]
  · intro Y d m p h v u r i j k
    apply ((((h (column 4 (by decide))).atIndex i).atIndex j).atIndex k).congr
    intro y
    simp only [data,position,choice,direction,read_row]
  · intro Y d m p h z w
    have ss := vs.prod (us.prod ds)
    letI : ∀ x : Game, DecidableEq x.1.Sym := fun x => symEq x.1
    have bools : Presents input 1 (fun _ => Listing.bool) (fun _ => Bool.toNat) :=
      ⟨by intro x i j; cases i <;> cases j <;> simp,constant _⟩
    have mm : Presents input 1 (fun x => masks x.1) (fun x => maskName x.1) :=
      ss.func bools
    letI : ∀ y, DecidableEq (Mask (p y).1) := fun y => (symbols (p y).1).decFunc
    exact (mm.lift h).get (w := fun y a => ((p y).1.acc a).toNat) w (h (column 5 (by decide)))

theorem exclusive (x : F.V) (E : F.Eve x) (A : F.Adam x) : False := by
  let R := E.S × A.S
  let answer (y : R) := A.reply y.2 (E.pos y.1) (E.play y.1)
  let next (y : R) : R :=
    (E.update y.1 (answer y), A.update y.2 (E.pos y.1) (E.play y.1))
  let run : Nat → R := Nat.rec (motive := fun _ => R) (E.start,A.start) (fun _ z => next z)
  have fair := E.fair (fun i => (run i).1) (fun i => answer (run i)) rfl (fun _ => rfl)
  exact A.unfair (fun i => (run i).2) (fun i => E.pos (run i).1) (fun i => E.play (run i).1)
    rfl E.init (fun _ => E.legal _) (fun _ => rfl) (fun _ => E.step _ _) fair

theorem correct (x : F.V) :
    (Monitor.test F x).toNat = 1 ↔ Nonempty (F.Eve x) := by
  cases h : Monitor.test F x with
  | true => exact iff_of_true rfl (Monitor.yes F x h)
  | false =>
    obtain ⟨A⟩ := Monitor.no F x h
    exact iff_of_false (by decide) (fun ⟨E⟩ => exclusive F x E A)

/-- A single code on the first tape, a decision bit on the second. -/
theorem decision :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ x : Game, ∃ t : Store,
      Reaches program (0,encode m (Pilot.input input 1 x)) (program.length,encode m t) ∧
      Pilot.step program (program.length,encode m t) = none ∧ t 1 ≤ 1 ∧
      (t 1 = 1 ↔ Nonempty (x.1.Eve x.2)) := by
  obtain ⟨m,h,p,out⟩ := solve
  refine ⟨m,h,p,fun x => ?_⟩
  obtain ⟨t,_,e,path,halt⟩ := out x
  refine ⟨t,path,halt,?_,e ▸ ?_⟩
  · rw [e]; dsimp only; cases Monitor.test x.1 x.2 <;> decide
  exact correct _ _

end Pilot.Games.Muller

#print axioms Pilot.Games.muller
#print axioms Pilot.Games.Muller.solve
#print axioms Pilot.Games.Muller.decision

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Games.muller, ``Pilot.Games.Muller.solve, ``Pilot.Games.Muller.decision] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
