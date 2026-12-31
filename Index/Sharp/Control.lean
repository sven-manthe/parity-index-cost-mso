import Index.FiniteWords

/-! Working with finite control types and whole actions before
numbering the states, moves and counters of an S machine. -/
namespace Index
namespace Listing

variable {X Y : Type}

def option (xs : Listing X) : Listing (Option X) where
  elems := none :: xs.elems.map some
  covers
    | none => List.mem_cons_self
    | some x => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, xs.covers x, rfl⟩)

def func [DecidableEq X] (xs : Listing X) (ys : Listing Y) : Listing (X → Y) where
  elems := (arr xs.elems.length ys).elems.map (fun f x => f (xs.code x))
  covers f := List.mem_map.mpr ⟨fun i => f (xs.read i),
    (arr xs.elems.length ys).covers _, funext fun _ => by simp⟩

def decFunc [DecidableEq Y] (xs : Listing X) : DecidableEq (X → Y) :=
  fun f g => decidable_of_iff (xs.elems.map f = xs.elems.map g)
    ⟨fun h => funext (fun x => List.map_inj_left.mp h x (xs.covers x)), fun h => h ▸ rfl⟩

end Listing

namespace Sharp

def advance : SOp → Nat → Nat
  | .hold, n => n
  | .increment, n => n + 1
  | .clear, _ | .checkReset, _ => 0

/-- At each step any choice is legal. The greedy rule can see the
current counter values. The machine itself never branches on them. -/
structure Trans (X : Type) where
  Q : Type
  C : Type
  U : Type
  states : Listing Q
  counters : Listing C
  choices : Listing U
  eqQ : DecidableEq Q
  eqU : DecidableEq U
  start : Q
  step : Q → X → U → Q × Nat × (C → SOp)
  greedy : Nat → Q → X → (C → Nat) → U

namespace Trans
variable {X : Type} (T : Trans X)

structure Trace (s : Nat → X) (u : Nat → T.U) (q : Nat → T.Q)
    (v : Nat → T.C → Nat) (p : Nat → Nat) : Prop where
  init : q 0 = T.start
  zero : ∀ c, v 0 c = 0
  next : ∀ i, q (i+1) = (T.step (q i) (s i) (u i)).1
  count : ∀ i c, v (i+1) c = advance ((T.step (q i) (s i) (u i)).2.2 c) (v i c)
  priority : ∀ i, p i = (T.step (q i) (s i) (u i)).2.1

def Checks (s : Nat → X) (u : Nat → T.U) (q : Nat → T.Q)
    (v : Nat → T.C → Nat) (k : Nat) : Prop :=
  ∀ i c, (T.step (q i) (s i) (u i)).2.2 c = .checkReset → k < v i c

def toWord : SWord X :=
  letI := T.eqQ
  { states := T.states.elems.length
    moves := T.choices.elems.length
    counters := T.counters.elems.length
    start := T.states.code T.start
    legal := fun _ _ _ => true
    next := fun q x u => T.states.code (T.step (T.states.read q) x (T.choices.read u)).1
    priority := fun q x u => (T.step (T.states.read q) x (T.choices.read u)).2.1
    action := fun q x u c => (T.step (T.states.read q) x (T.choices.read u)).2.2 (T.counters.read c) }

end Trans
end Sharp
end Index
