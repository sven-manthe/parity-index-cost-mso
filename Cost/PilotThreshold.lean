import Cost.PilotWrite

namespace Cost.Projection.Threshold
open Index Index.Round Pilot Pilot.Games Pilot.Tree.Joint Effective
variable {l : Nat} (T : TreeTable l) {X : Type 1} {e : X → Store} {n : Nat}
    {k : X → Nat}

def events : Listing (Option (Incoming T)) :=
  ((Listing.fin T.states).prod
    ((Listing.fin l).prod ((Listing.fin T.moves).prod .bool))).option

local instance : DecidableEq (Incoming T) :=
  inferInstanceAs (DecidableEq (Fin T.states × Fin l × Fin T.moves × Bool))

def name (k : Nat) (q : State T k) :=
  pair q.1.val (pair (array Fin.val q.2.1) (number (events T) q.2.2))

theorem present (h : Builds e n k) :
    Presents e n (fun x => states T (k x)) (fun x => name T (k x)) := by
  have counter : Presents e n (fun x => Listing.arr T.counters (.fin (k x+2)))
      (fun _ => array Fin.val) := by
    refine ⟨?_,arrays _ _ (finite h.succ.succ).lst (constant _)⟩
    intro x a b eq
    funext i
    apply Fin.ext
    exact (array_read Fin.val a i).symm.trans ((congrArg (fun z => Pilot.priority z i.val) eq).trans
      (array_read Fin.val b i))
  have ev : Presents e n (fun _ => events T) (fun _ => number (events T)) :=
    ⟨fun _ a b => (number_eq _ a b).mp,constant _⟩
  exact (finite (constant T.states)).prod (counter.prod ev)

theorem any_fixed {U : Type} (xs : List U) (f : U → X → Bool) (h : ∀ a, Tests e n (f a)) :
    Tests e n (fun x => xs.any fun a => f a x) := by
  induction xs with
  | nil => exact constant 0
  | cons a xs ih => exact (h a).either ih

variable {q : ∀ x, State T (k x)}
theorem fields (h : Builds e n (fun x => name T (k x) (q x))) :
    Builds e n (fun x => (q x).1.val) ∧
    (∀ i, Builds e n (fun x => ((q x).2.1 i).val)) ∧
    Builds e n (fun x => number (events T) (q x).2.2) := by
  have a := h.head
  have b := h.tail.head
  have c := h.tail.tail
  simp only [name,head,tail,select_pair] at a b c
  exact ⟨a,fun i => (b.atIndex (constant i.val)).congr (by intro; exact array_read ..),c⟩

theorem update (h : Builds e n k) (v : ∀ x, Fin (k x+2)) (b : Builds e n (fun x => (v x).val))
    (op : SOp) : Builds e n (fun x => (satStep (k x) op (v x)).val) := by
  have a : Builds e n (fun x => Sharp.advance op (v x).val) := by
    cases op
    · exact b
    · exact b.succ
    · exact constant 0
    · exact constant 0
  apply (a.sub (a.sub h.succ)).congr
  intro x
  simp only [satStep,clip]
  omega

theorem compute_step (h : Builds e n k) (b : Builds e n (fun x => name T (k x) (q x)))
    (a : Fin l) (m : Fin T.moves) (d : Bool) :
    Builds e n (fun x => name T (k x) (step T (k x) (q x) a m d)) := by
  obtain ⟨s,v,_⟩ := fields T b
  apply finite_switch (fun x => (q x).1) s (fun t x =>
    pair (T.next t a m d).val (pair
      (array Fin.val (fun i => satStep (k x) (T.action t a m d i) ((q x).2.1 i)))
      (number (events T) (some (t,a,m,d)))))
  intro t
  apply (constant _).pair
  apply Builds.pair _ (constant _)
  let f (i : Fin T.counters) (x : X) :=
    (satStep (k x) (T.action t a m d i) ((q x).2.1 i)).val
  have each (i) : Builds e n (f i) := update h _ (v i) _
  have over (xs : List (Fin T.counters)) : Builds e n (fun x => pack (xs.map (fun i => f i x))) := by
    induction xs with
    | nil => exact constant 0
    | cons i xs ih => exact (each i).succ.pair ih
  apply (over (List.finRange _)).congr
  intro x
  simp [List.finRange,List.map_ofFn,array,f,Function.comp_def]

theorem compute_check (h : Builds e n k) (b : Builds e n (fun x => name T (k x) (q x)))
    (a : Fin l) (m : Fin T.moves) (d : Bool) :
    Tests e n (fun x => check T (k x) (q x) a m d) := by
  obtain ⟨s,v,_⟩ := fields T b
  apply finite_switch (fun x => (q x).1) s (fun t x =>
    (T.legal t a m d && !((List.finRange T.counters).any fun i =>
      decide (T.action t a m d i = .checkReset ∧ ((q x).2.1 i).val ≤ k x))).toNat)
  intro t
  apply Tests.both (constant _)
  apply Tests.neg
  apply any_fixed
  intro i
  apply (Tests.both (constant (decide (T.action t a m d i = .checkReset)).toNat) ((v i).le h)).congr
  intro x
  simp

theorem uniform (h : Builds e n k) :
    Builds e n (fun x => table (Table.write (aut T (k x)))) := by
  let pres := present T h
  apply Computation.write _ (Games.size pres.lst)
  · intro Y d m p b i hi
    let r y := (states T (k (p y))).read (i y)
    have z : Builds d m (fun y => name T (k (p y)) (start T (k (p y)))) := by
      apply (constant T.start.val).pair
      apply Builds.pair _ (constant (number (events T) none))
      apply (constant (pack (List.ofFn (fun _ : Fin T.counters => 0)))).congr
      intro y
      simp [array,start,clip]
    apply ((vectorRead (pres.lift b) hi).equal z).congr
    intro y
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun eq => pres.inj (p y) eq,congrArg (name T (k (p y)))⟩
  · intro Y d m p b i hi
    let r y := (states T (k (p y))).read (i y)
    let pr (o : Option (Incoming T)) := match o with
      | none => 0
      | some (s,a,u,c) => T.priority s a u c
    have z := (fields T (vectorRead (pres.lift b) hi)).2.2
    exact ((constant (row (events T) pr)).atIndex z).congr (by intro y; exact read_row ..)
  · intro Y d m p b a i j r ha hi hj hr
    let s (i : ∀ y, Fin (aut T (k (p y))).states) y := (states T (k (p y))).read (i y)
    have q := vectorRead (pres.lift b) hi
    have left := vectorRead (pres.lift b) hj
    have right := vectorRead (pres.lift b) hr
    apply finite_switch a ha (fun t y => (trans T (k (p y)) t (s i y) (s j y) (s r y)).toNat)
    intro t
    unfold trans Sharp.B.test
    apply any_fixed
    intro u
    apply Tests.both
    · exact (compute_check T (b h) q t u false).both (compute_check T (b h) q t u true)
    · apply ((left.equal (compute_step T (b h) q t u false)).both
        (right.equal (compute_step T (b h) q t u true))).congr
      intro y
      apply congrArg Bool.toNat
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact and_congr ⟨fun eq => pres.inj (p y) eq,congrArg (name T (k (p y)))⟩ ⟨fun eq => pres.inj (p y) eq,congrArg (name T (k (p y)))⟩

end Cost.Projection.Threshold
