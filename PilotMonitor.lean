import PilotTypes

/-! Uniform computation of the completion monitor on an arbitrary
finite Muller arena. Entries in the symbol list can recur. -/
namespace Pilot.Games
open Index Index.Limit Index.Limit.Monitor

namespace Completion

variable {X Y : Type 1} {e : X → Store} {n : Nat}
    {d : Y → Store} {m : Nat} {p : Y → X}
    {F : X → Arena} {sym : ∀ i, (F i).Sym → Nat}

theorem left {f g : X → Nat} (h : Builds e n (fun i => pair (f i) (g i))) :
    Builds e n f := h.head.congr (by intro; exact select_pair ..)

theorem right {f g : X → Nat} (h : Builds e n (fun i => pair (f i) (g i))) :
    Builds e n g := h.tail.congr (by intro; exact select_pair ..)

structure Input (e : X → Store) (n : Nat) (F : X → Arena)
    (sym : ∀ i, (F i).Sym → Nat) : Prop where
  ss : Presents e n (fun x => symbols (F x)) sym
  acc : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (z : ∀ y, Mask (F (p y))), Builds d m (fun y => maskName (F (p y)) (z y)) →
      Tests d m (fun y => (F (p y)).acc (z y))

theorem Input.lift (t : Input e n F sym) (h : Access e n d m p) :
    Input d m (fun i => F (p i)) (fun i => sym (p i)) :=
  ⟨t.ss.lift h,fun _ a => t.acc _ (h.comp a)⟩

theorem Input.mm (t : Input e n F sym) :
    Presents e n (fun i => masks (F i)) (fun i => maskName (F i)) := by
  letI : ∀ x, DecidableEq ((F x).Sym) := fun x => symEq (F x)
  have bools : Presents e n (fun _ => Listing.bool) (fun _ => Bool.toNat) :=
    ⟨by intro x i j; cases i <;> cases j <;> simp,constant _⟩
  exact t.ss.func bools

theorem Input.bit (t : Input e n F sym) {z : ∀ i, Mask (F i)} {a : ∀ i, (F i).Sym}
    (h : Builds e n (fun i => maskName (F i) (z i)))
    (s : Builds e n (fun i => sym i (a i))) :
    Tests e n (fun i => z i (a i)) := by
  letI : ∀ x, DecidableEq ((F x).Sym) := fun x => symEq (F x)
  exact t.ss.get (w := fun i x => (z i x).toNat) s h

def memory (F : Arena) (q : Seen F) := row (masks F) fun z => maskName F (q z)

theorem Input.read (t : Input e n F sym) {q : ∀ i, Seen (F i)} {z : ∀ i, Mask (F i)}
    (r : Builds e n (fun i => memory (F i) (q i)))
    (h : Builds e n (fun i => maskName (F i) (z i))) :
    Builds e n (fun i => maskName (F i) (q i (z i))) := by
  letI : ∀ x, DecidableEq (Mask (F x)) := fun x => (symbols (F x)).decFunc
  exact t.mm.get (w := fun i x => maskName (F i) (q i x)) h r

theorem Input.zero (t : Input e n F sym) :
    Builds e n (fun i => maskName (F i) (empty (F i))) :=
  maps (fun i => (symbols (F i)).elems) sym _ t.ss.lst (fun _ _ _ _ => constant 0)

theorem Input.init (t : Input e n F sym) :
    Builds e n (fun i => stateName (F i) (start (F i))) :=
  (maps (fun i => (masks (F i)).elems) (fun i => maskName (F i))
    (fun i _ => maskName (F i) (empty (F i))) t.mm.lst
    (fun _ h _ _ => h t.zero)).pair t.zero

private theorem count {A} (z : A → Bool) (xs : List A) :
    xs.foldr (fun a n => (z a).toNat + n) 0 = (xs.filter z).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons,ih]; cases h : z a <;> simp [h,Nat.add_comm]

theorem Input.weight (t : Input e n F sym) {z : ∀ i, Mask (F i)}
    (h : Builds e n (fun i => maskName (F i) (z i))) :
    Builds e n (fun i => score (F i) (z i)) := by
  have a := folds (fun i => (symbols (F i)).elems) sym (fun _ => id)
    (fun i x j => (z i x).toNat + j) (fun _ => 0) t.ss.lst (constant 0)
    (fun _ r _ _ s w => Builds.add ((t.lift r).bit (r h) s) w)
  have b := t.acc id (fun u => u) z h
  apply (((constant 2).mul a).add b.neg).congr
  intro i
  simp only [id_eq,count,score]
  cases (F i).acc (z i) <;> rfl

local instance (G : Arena) : DecidableEq G.Sym := symEq G

theorem Input.same (t : Input e n F sym) {a b : ∀ i, (F i).Sym}
    (l : Builds e n (fun i => sym i (a i))) (r : Builds e n (fun i => sym i (b i))) :
    Tests e n (fun i => decide (a i = b i)) :=
  (l.equal r).congr (by intro i; simp only [(t.ss.inj i).eq_iff])

variable {q : ∀ i, Seen (F i)} {a : ∀ i, (F i).Sym}

theorem Input.full (t : Input e n F sym)
    (r : Builds e n (fun i => memory (F i) (q i)))
    (s : Builds e n (fun i => sym i (a i))) {z : ∀ i, Mask (F i)}
    (h : Builds e n (fun i => maskName (F i) (z i))) :
    Tests e n (fun i => done (F i) (q i) (a i) (z i)) := by
  have b := t.read r h
  unfold done
  apply everyTest _ sym _ t.ss.lst
  intro Y d m p u y v
  have l := t.lift u
  exact (((l.bit (u h) v).neg).either (l.bit (u b) v)).either (l.same (u s) v)

theorem Input.update (t : Input e n F sym)
    (r : Builds e n (fun i => memory (F i) (q i)))
    (s : Builds e n (fun i => sym i (a i))) :
    Builds e n (fun i => memory (F i) (record (F i) (q i) (a i))) := by
  unfold memory row maskName
  apply maps _ (fun i => maskName (F i)) _ t.mm.lst
  intro Y d m p u z h
  have l := t.lift u
  have b := l.read (u r) h
  have j := l.full (u r) (u s) h
  apply maps (fun y => (symbols (F (p y))).elems) (fun y => sym (p y)) _ l.ss.lst
  intro Z c k g t' y v
  have w := l.lift t'
  have test := Tests.both (Tests.neg (t' j)) ((w.bit (t' b) v).either (w.same (t' (u s)) v))
  apply Builds.congr test
  intro i
  dsimp only [record]
  cases done (F (p (g i))) (q (p (g i))) (a (p (g i))) (z (g i)) <;> rfl

private theorem best_fold (G : Arena) (u : Seen G) (v : G.Sym) (ms : List (Mask G)) :
    ms.foldr (fun z b => if done G u v z ∧ score G b < score G z then z else b)
      (empty G) = best G u v ms := by
  induction ms with
  | nil => rfl
  | cons z ms ih => rw [List.foldr_cons,ih,best]

theorem Input.maximum (t : Input e n F sym)
    (r : Builds e n (fun i => memory (F i) (q i)))
    (s : Builds e n (fun i => sym i (a i))) :
    Builds e n (fun i => maskName (F i)
      (best (F i) (q i) (a i) (masks (F i)).elems)) := by
  simp only [← best_fold]
  apply folds _ (fun i => maskName (F i)) _ _ _ t.mm.lst t.zero
  intro Y d m p u z b h k
  have l := t.lift u
  have w := (l.full (u r) (u s) h).both ((l.weight k).succ.le (l.weight h))
  apply ((Builds.mul w h).add (Builds.mul w.neg k)).congr
  intro i
  dsimp only
  cases done (F (p i)) (q (p i)) (a (p i)) (z i)
  · simp
  by_cases lt : score (F (p i)) (b i) < score (F (p i)) (z i) <;>
    simp [lt,Nat.succ_le_iff]

theorem Input.transition (t : Input e n F sym)
    {z : ∀ i, State (F i)} (h : Builds e n (fun i => stateName (F i) (z i)))
    (s : Builds e n (fun i => sym i (a i))) :
    Builds e n (fun i => stateName (F i) (Monitor.step (F i) (z i) (a i))) := by
  have b : Builds e n (fun i => memory (F i) (z i).1) := left h
  exact (t.update b s).pair (t.maximum b s)
end Completion

open Completion

set_option maxHeartbeats 500000 in
theorem muller {X : Type 1} {e : X → Store} {n : Nat}
    (F : X → Arena) {a : ∀ x, (F x).V → Nat}
    {b : ∀ x, (F x).U → Nat} {c : ∀ x, (F x).D → Nat}
    (vs : Presents e n (fun x => (F x).vertices) a)
    (us : Presents e n (fun x => (F x).moves) b)
    (ds : Presents e n (fun x => (F x).dirs) c)
    (legal : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (v : ∀ y, (F (p y)).V) (u : ∀ y, (F (p y)).U),
      Builds d m (fun y => a (p y) (v y)) → Builds d m (fun y => b (p y) (u y)) →
      Tests d m (fun y => (F (p y)).legal (v y) (u y)))
    (next : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (v : ∀ y, (F (p y)).V) (u : ∀ y, (F (p y)).U) (r : ∀ y, (F (p y)).D),
      Builds d m (fun y => a (p y) (v y)) → Builds d m (fun y => b (p y) (u y)) →
      Builds d m (fun y => c (p y) (r y)) →
      Builds d m (fun y => a (p y) ((F (p y)).next (v y) (u y) (r y))))
    (acc : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : ∀ y, Mask (F (p y))), Builds d m (fun y => maskName (F (p y)) (z y)) →
      Tests d m (fun y => (F (p y)).acc (z y)))
    (x : ∀ i, (F i).V) (start : Builds e n (fun i => a i (x i))) :
    Tests e n (fun i => Monitor.test (F i) (x i)) := by
  let sym (i : X) (s : (F i).Sym) := pair (a i s.1) (pair (b i s.2.1) (c i s.2.2))
  have t : Input e n F sym := ⟨vs.prod (us.prod ds),acc⟩
  have v := product_vertices F vs us ds
  let G (i : X) := product (F i)
  have g : Given e n G := by
    refine prepare (G := G) v us ds ?_ ?_ ?_
    · intro Y d m p h i y k
      exact (t.lift h).weight (z := fun j => (y j).2.2) (right (right k))
    · intro Y d m p h y u z k
      exact legal p h (fun j => (y j).1) u (left z) k
    · intro Y d m p h y u r z k l
      have q := next p h (fun j => (y j).1) u r (left z) k l
      exact q.pair ((t.lift h).transition (z := fun j => (y j).2)
        (a := fun j => ((y j).1,u j,r j)) (right z) ((left z).pair (k.pair l)))
  letI : ∀ i, DecidableEq (G i).V := fun i => (G i).eq
  exact test g (a := fun i => (x i,Monitor.start (F i))) (v.index (a := fun i => (x i,Monitor.start (F i))) (start.pair t.init))

end Pilot.Games
