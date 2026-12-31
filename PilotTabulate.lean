import PilotJoint

/-! Generating the synchronized input for a regular guard.
Allow repeated entries of all listings in the tree machine. -/
namespace Pilot.Tree.Joint
open Index Index.Limit
open Pilot.Games (Presents)

variable {X : Type 1} {e : X → Store} {n : Nat}
    {l : X → Nat} {S : ∀ x, STree (l x)} {A : ∀ x, Table (l x)}
    {qs : ∀ x, (S x).Q → Nat} {ms : ∀ x, (S x).M → Nat} {cs : ∀ x, (S x).C → Nat}

/-- All observations of one edge are uniform in the same inputs.
The counter itself is a separate argument, so the first three
computations are also available when there are no counters. -/
structure Presented (e : X → Store) (n : Nat) {l : X → Nat} (S : ∀ x, STree (l x))
    (qs : ∀ x, (S x).Q → Nat) (ms : ∀ x, (S x).M → Nat)
    (cs : ∀ x, (S x).C → Nat) : Prop where
  states : Presents e n (fun x => (S x).states) qs
  moves : Presents e n (fun x => (S x).moves) ms
  counters : Presents e n (fun x => (S x).counters) cs
  start : Builds e n (fun x => qs x (S x).start)
  cells : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (q : ∀ y, (S (p y)).Q) (a : ∀ y, Fin (l (p y))) (u : ∀ y, (S (p y)).M) (i : Bool),
    Builds d m (fun y => qs (p y) (q y)) → Builds d m (fun y => (a y).val) →
    Builds d m (fun y => ms (p y) (u y)) →
    Tests d m (fun y => (S (p y)).legal (q y) (a y) (u y) i) ∧
    Builds d m (fun y => qs (p y) ((S (p y)).next (q y) (a y) (u y) i)) ∧
    Builds d m (fun y => (S (p y)).priority (q y) (a y) (u y) i)
  action : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (q : ∀ y, (S (p y)).Q) (a : ∀ y, Fin (l (p y))) (u : ∀ y, (S (p y)).M)
      (i : Bool) (c : ∀ y, (S (p y)).C),
    Builds d m (fun y => qs (p y) (q y)) → Builds d m (fun y => (a y).val) →
    Builds d m (fun y => ms (p y) (u y)) → Builds d m (fun y => cs (p y) (c y)) →
    Builds d m (fun y => sName ((S (p y)).action (q y) (a y) (u y) i (c y)))

theorem vector {k : X → Nat} {f : ∀ x, Fin (k x) → Nat} (h : Builds e n k)
    (stepF : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : ∀ y, Fin (k (p y))), Builds d m (fun y => (z y).val) →
      Builds d m (fun y => f (p y) (z y))) :
    Builds e n (fun x => vec (f x)) := by
  apply (maps (fun x => List.finRange (k x)) (fun _ => Fin.val) f (finite h).lst stepF).congr
  intro x
  simp only [vec,array,id_eq,List.finRange,List.map_ofFn,Function.comp_def]

theorem vectorRead {U : X → Type} {L : ∀ x, Listing (U x)} {g : ∀ x, U x → Nat}
    (h : Presents e n L g) {v : ∀ x, (L x).Id} (i : Builds e n (fun x => (v x).val)) :
    Builds e n (fun x => g x ((L x).read (v x))) := by
  apply (h.lst.atIndex i).congr
  intro x
  unfold Games.row
  rw [priority_eq _ _ (by simp),List.getElem_map]
  rfl

theorem directions {f : X → Bool → Nat} (a : ∀ i, Builds e n (fun x => f x i)) :
    Builds e n (fun x => dir (f x)) :=
  (a false).succ.pair ((a true).succ.pair (constant 0))

def guarded (S : STree k) (A : Table k) : Instance := ⟨k,S.tabulate,guard A.read⟩


variable (t : Presented e n S qs ms cs) (r : Builds e n (fun x => table (A x)))

private theorem rows (hl : Builds e n l) (t : Presented e n S qs ms cs)
    {f : ∀ x, (S x).Q → Fin (l x) → (S x).M → Bool → Nat}
    (entry : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (q : ∀ y, (S (p y)).Q) (a : ∀ y, Fin (l (p y))) (u : ∀ y, (S (p y)).M) (i : Bool),
      Builds d m (fun y => qs (p y) (q y)) → Builds d m (fun y => (a y).val) →
      Builds d m (fun y => ms (p y) (u y)) →
      Builds d m (fun y => f (p y) (q y) (a y) (u y) i)) :
    Builds e n (fun x => vec fun q => vec fun a => vec fun u => dir fun i =>
      f x ((S x).states.read q) a ((S x).moves.read u) i) := by
  apply vector (Games.size t.states.lst)
  intro Y d m p b q hq
  have v := vectorRead (t.states.lift b) hq
  apply vector (b hl)
  intro Z j k s c a ha
  apply vector (c (b (Games.size t.moves.lst)))
  intro W w o g z u hu
  have z' : Access e n w o (fun y => p (s (g y))) := b.comp (c.comp z)
  have mv := vectorRead (t.moves.lift z') hu
  apply directions
  intro i
  exact entry _ z' _ _ _ i (z (c v)) (z ha) mv

private theorem deltaRows {k : X → Nat} (hl : Builds e n l) (hk : Builds e n k)
    {f : ∀ x, Fin (l x) → Fin (k x) → Fin (k x) → Fin (k x) → Nat}
    (entry : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (a : ∀ y, Fin (l (p y))) (q i j : ∀ y, Fin (k (p y))),
      Builds d m (fun y => (a y).val) → Builds d m (fun y => (q y).val) →
      Builds d m (fun y => (i y).val) → Builds d m (fun y => (j y).val) →
      Builds d m (fun y => f (p y) (a y) (q y) (i y) (j y))) :
    Builds e n (fun x => vec fun a => vec fun q => vec fun i => vec fun j =>
      f x a q i j) := by
  apply vector hl
  intro _ _ _ _ b _ ha
  apply vector (b hk)
  intro _ _ _ _ c _ hq
  apply vector (c (b hk))
  intro _ _ _ _ z _ hi
  apply vector (z (c (b hk)))
  intro _ _ _ _ u _ hj
  exact entry _ (b.comp (c.comp (z.comp u))) _ _ _ _ (u (z (c ha))) (u (z hq)) (u hi) hj

private theorem assemble (g : X → Instance)
    (h : ∀ i, i < 15 → Builds e n (fun x => column (g x) i)) :
    Builds e n (fun x => code (g x)) := by
  suffices ∀ xs : List Nat, (∀ i ∈ xs, i < 15) →
      Builds e n (fun x => pack (xs.map (column (g x)))) from
    this (List.range 15) (by simp)
  intro xs
  induction xs with
  | nil => exact fun _ => constant 0
  | cons i xs ih =>
    intro bound
    exact (h i (bound i (by simp))).succ.pair (ih fun j mem => bound j (by simp [mem]))

include t r in
theorem tabulate : Builds e n (fun x => code (guarded (S x) (A x))) := by
  have hl : Builds e n l := r.head.congr (by intro; simp [table,head,select_pair])
  have hk : Builds e n (fun x => (A x).states) :=
    r.tail.head.congr (by intro; simp [table,head,tail,select_pair])
  letI : ∀ x, DecidableEq (S x).Q := fun x => (S x).stateEq
  apply assemble
  intro i hi
  match i with
  | 0 => exact hl
  | 1 => exact Games.size t.states.lst
  | 2 => exact Games.size t.moves.lst
  | 3 => exact Games.size t.counters.lst
  | 4 => exact hk
  | 5 => exact constant 0
  | 6 => exact t.states.index t.start
  | 7 =>
    apply vector hk
    intro Y d m p b q hq
    apply ((b r).tail.tail.head.lookup hq).congr
    intro y
    simp [table,tail,head,select_pair,lookup_eq,guarded,Index.guard,Table.read,List.mem_map,Fin.val_inj]
  | 8 =>
    exact rows hl t (f := fun x q a u i => ((S x).legal q a u i).toNat)
      (fun p b q a u i hq ha hu => (t.cells p b q a u i hq ha hu).1)
  | 9 =>
    apply deltaRows hl hk
    intro Y d m p b a q u v ha hq hu hv
    apply ((b r).tail.tail.tail.tail.lookup (hq.pair (ha.pair (hu.pair hv)))).congr
    intro y
    simp only [table,tail,select_pair,lookup_eq]
    change (decide (tuple (q y,a y,u y,v y) ∈ (A (p y)).transitions.map tuple)).toNat =
      ((A (p y)).read.delta (a y) (q y) (u y) (v y)).toNat
    simp [Table.read,List.mem_map,tuple_eq]
  | 10 =>
    apply rows hl t (f := fun x q a u i => Games.number (S x).states ((S x).next q a u i))
    intro Y d m p b q a u i hq ha hu
    exact (t.states.lift b).index (t.cells _ b _ _ _ i hq ha hu).2.1
  | 11 =>
    exact rows hl t (f := fun x => (S x).priority)
      (fun p b q a u i hq ha hu => (t.cells p b q a u i hq ha hu).2.2)
  | 12 =>
    apply vector hk
    intro Y d m p b q hq
    apply ((b r).tail.tail.tail.head.atIndex hq).congr
    intro y
    simp only [table,tail,head,select_pair]
    rw [priority_eq _ _ (by simp),Vector.getElem_toList]
    rfl
  | 13 =>
    apply rows hl t (f := fun x q a u i => vec fun c =>
      sName ((S x).action q a u i ((S x).counters.read c)))
    intro Y d m p b q a u i hq ha hu
    apply vector (b (Games.size t.counters.lst))
    intro Z j k s w c hc
    exact t.action _ (b.comp w) _ _ _ i _ (w hq) (w ha) (w hu)
      (vectorRead (t.counters.lift (b.comp w)) hc)
  | 14 =>
    apply deltaRows hl hk
    intro Y d m p b a q i j ha hq hi hj
    apply directions
    intro r
    exact (constant 0).congr (by intro; simp [vec,array,guarded,Index.guard,pack])
  | _+15 => omega

include t r in
theorem guardedInput : Input e n
    (fun x => joint (S x).tabulate (Index.guard (A x).read))
    (fun x => vertex (guarded (S x) (A x))) (fun x => move (guarded (S x) (A x))) :=
  prepare (fun x => guarded (S x) (A x)) (tabulate t r)

end Pilot.Tree.Joint

#print axioms Pilot.Tree.Joint.tabulate
#print axioms Pilot.Tree.Joint.guardedInput

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Tree.Joint.tabulate, ``Pilot.Tree.Joint.guardedInput] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
