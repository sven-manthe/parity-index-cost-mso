import Index

/-! Small evaluations of the executable constructions with no external
oracle. Run with lake env lean Smoke.lean after lake build. -/
namespace Index.Smoke
open Factor

-- The bound hidden in the proof is not the index returned by search.
#guard (Least.find (fun k => k == 27 || k == 500) ⟨500,by decide⟩).val == 27
#guard (Least.find (fun k => k == 0) ⟨0,by decide⟩).val == 0

def A : Aut 1 := ⟨1,fun _ => true,fun _ => 0,fun _ _ _ _ => true⟩
def G := A.game 1 0
def q : Fin G.states := ⟨0,by decide⟩

-- There is one possible state, one move, one target, two listed
-- replies and one private label. Only two of the three rows are legal.
#guard (Word.rows G 1).length == 3
#guard (Word.alphabet G 1 ⟨0,by decide⟩).length == 2

def sym : Word.Symbol G 1 :=
  ⟨⟨0,by decide⟩,fun _ => true,fun _ _ _ => some (⟨0,by decide⟩,0),false⟩
def alphabet := Word.letters G 1
#guard decide (alphabet.read (alphabet.code sym) = sym)
#guard !(decide (sym = {sym with dir := true}))

-- At cap zero there are five monitor states (including the failed
-- cell) and four ordered pairs of guessed replies. Only one pair
-- takes the two correct directions.
def candidate := capAut G q 0
#guard candidate.states == 20
#guard ((List.finRange candidate.states).filter candidate.initial).length == 4
#guard ((List.finRange candidate.states).all (fun i => candidate.priority i == 1))

-- Exercise the finite word and tree tables as data, without asking
-- for a translated word machine or deciding domination.
def B := (Word.tester G (0 : Fin 1)).tabulate alphabet
#guard B.states == 16
#guard B.counters == 1
#guard ((List.finRange B.states).filter B.initial).length == 2
#guard A.free.tabulate.moves == 1
#guard A.free.tabulate.states == 2
#guard A.free.tabulate.counters == 0
end Index.Smoke

namespace Index.Smoke
-- One accepting state with no counters. The first occurrence sets the
-- prefix color, and the next step completes an accepting return.
def unitWord : WordTable 1 :=
  ⟨1,0,fun _ => true,fun _ _ _ => true,fun _ _ _ => 0,fun _ _ _ => Fin.elim0⟩
def testReturn (allow : Bool) :=
  let S := Sharp.words.convert { unitWord with legal := fun _ _ _ => allow }
  if h : 0 < S.moves then
    let u := fun _ : Nat => (⟨0,h⟩ : S.Out)
    let q := S.state (fun _ => 0) u
    (S.priority (q 0) 0 (u 0), S.priority (q 1) 0 (u 1))
  else (9,9)
#guard testReturn true == (0,1)
#guard testReturn false == (2,2)
end Index.Smoke

namespace Index.Smoke
-- Two simultaneous parity requirements. Alternation works when the
-- controller can choose the next state. Holding a state forever spoils it.
def two (forced : Bool) : Pair.FiniteGame where
  V := Bool
  U := Bool
  D := Bool
  defaultD := false
  vertices := .bool
  moves := .bool
  dirs := .bool
  eq := inferInstance
  eqU := inferInstance
  legal := fun _ _ => true
  next := fun x u d => if forced && d then x else u
  pr := fun i x => if x = i then 2 else 1

#guard (two false).test true
#guard !(two true).test true

def one : Listing Unit := ⟨[()],by simp⟩
def tiny (legal flip : Bool) : Limit.Arena where
  V := Unit
  U := Unit
  D := Unit
  defaultD := ()
  vertices := one
  moves := one
  dirs := one
  eq := inferInstance
  eqU := inferInstance
  eqD := inferInstance
  legal := fun _ _ => legal
  next := fun _ _ _ => ()
  acc := fun m => m ((),(),()) != flip

#guard Limit.solver.test (tiny true false) ()
#guard !Limit.solver.test (tiny true true) ()
#guard !Limit.solver.test (tiny false false) ()

-- Table conversion is evaluated. The answers below are proved using
-- the specifications, without evaluating the entire decision algorithm.
def alternating : Index.Table 1 :=
  ⟨2,[0],#v[1,2],[(0,0,1,1),(1,0,0,0)]⟩
#guard (Index.Table.write alternating.read).transitions.length == 2

theorem accepts_all (t : List Bool → Fin 1) : alternating.accepts t := by
  let q := fun a : List Bool => (⟨a.length % 2, by omega⟩ : Fin 2)
  have bound : ∀ i : Fin 2, alternating.priority.get i ≤ 2 := by unfold alternating; decide
  refine ⟨q,by unfold alternating; decide,?_,fun β => ⟨2,?_,rfl,?_⟩⟩
  · intro a
    have z : t a = 0 := Subsingleton.elim _ _
    rw [z]
    have flip : ∀ i j : Fin 2, i ≠ j → (i,0,j,j) ∈ alternating.transitions := by unfold alternating; decide
    have same : q (a ++ [true]) = q (a ++ [false]) := by simp [q]
    rw [same]
    apply flip
    intro e
    have eq := congrArg Fin.val e
    simp [q] at eq
    omega
  · intro n
    refine ⟨2*n+1,by omega,?_⟩
    have odd : q ((List.range (2*n+1)).map β) = 1 := by
      apply Fin.ext
      simp [q]
    rw [odd]
    rfl
  · intro e recur
    obtain ⟨i,_,rfl⟩ := recur 0
    exact bound _

example : alternating.indexTest 1 1 = true :=
  (Index.Table.index_iff ..).mpr ⟨alternating,by unfold Index.Table.inside; decide,fun _ => Iff.rfl⟩

example : alternating.indexTest 1 0 = false := by
  rw [Bool.eq_false_iff,Ne,Index.Table.index_iff]
  rintro ⟨B,h,eq⟩
  obtain ⟨q,_,_,fair⟩ := (eq _).mpr (accepts_all (fun _ => 0))
  obtain ⟨d,o,even,_⟩ := fair (fun _ => false)
  obtain ⟨i,_,rfl⟩ := o 0
  have := h (q ((List.range i).map (fun _ => false)))
  omega

example : alternating.separate alternating 1 1 = none := by
  have hx := (Index.Table.accepts_iff ..).mpr (accepts_all (fun _ => 0))
  simp [Index.Table.separate,overlap _ hx hx]
end Index.Smoke

namespace Index.Smoke
-- The observer accepts the complement. Follow a prefix without
-- enumerating the space of all saturated counter valuations.
def observed (T : WordTable 1) :=
  let D := Guide.determinizer.make T
  (List.range 5).map (fun i => D.priority (D.state (fun _ => 0) i) 0)

#guard observed unitWord == [0,1,1,1,1]
#guard observed {unitWord with initial := fun _ => false} == [0,0,0,0,0]
end Index.Smoke

namespace Index.Smoke
-- Independent arithmetic checks of the parameters used for synthesis.
#guard Sharp.matrixCount unitWord == 2
#guard Sharp.threshold 2 0 == 3 * (4097^2 - 1)
#guard Limit.memory 1 == 8
#guard Limit.memory 2 == 1024
#guard (Factor.capAut G q 2).states == 52
end Index.Smoke
