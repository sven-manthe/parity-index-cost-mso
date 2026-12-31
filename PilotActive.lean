import PilotTask

/-! Compile the active counter arena, including its acceptance
test on arbitrary masks, from the operations of a joint task. -/
namespace Pilot.Tree
open Index Index.Limit Pilot.Games
variable {X : Type 1} {e : X → Store} {n : Nat}
    {F : X → Task} {a : ∀ x, (F x).V → Nat} {b : ∀ x, (F x).U → Nat}
    {Y : Type 1} {d : Y → Store} {m : Nat} {p : Y → X}

theorem Input.lift (t : Input e n F a b) (h : Access e n d m p) :
    Input d m (fun y => F (p y)) (fun y => a (p y)) (fun y => b (p y)) :=
  ⟨t.vs.lift h,t.us.lift h,h t.ns,h t.nb,
    fun _ g => t.initial _ (h.comp g),
    fun _ g => t.legal _ (h.comp g),
    fun _ g => t.next _ (h.comp g),
    fun _ g => t.sp _ (h.comp g),
    fun _ g => t.bp _ (h.comp g),
    fun _ g => t.sop _ (h.comp g),
    fun _ g => t.bop _ (h.comp g)⟩

private theorem fst {f g : X → Nat} (h : Builds e n (fun i => pair (f i) (g i))) :
    Builds e n f := h.head.congr (by intro; exact select_pair ..)

private theorem snd {f g : X → Nat} (h : Builds e n (fun i => pair (f i) (g i))) :
    Builds e n g := h.tail.congr (by intro; exact select_pair ..)

theorem bits : Presents e n (fun _ => Listing.bool) (fun _ => Bool.toNat) :=
  ⟨by intro x i j; cases i <;> cases j <;> simp,constant _⟩

theorem fins {f : X → Nat} (h : Builds e n f) :
    Presents e n (fun x => Listing.fin (f x)) (fun _ => Fin.val) := by
  refine ⟨fun _ => fun _ _ => Fin.ext,?_⟩
  simp only [row,Listing.fin,finRange_vals]
  exact range h

abbrev vec {k} (m : Fin k → Bool) := array Bool.toNat m
theorem vectors {f : X → Nat} (h : Builds e n f) :
    Presents e n (fun x => Listing.arr (f x) Listing.bool) (fun _ => vec) := by
  refine ⟨?_,arrays (fun _ => Listing.bool.elems) (fun _ => Bool.toNat) (constant _) h⟩
  intro x u v eq
  funext i
  have t := congrArg (fun z => priority z i.val) eq
  simp only [vec,array_read] at t
  cases hu : u i <;> cases hv : v i <;> simp [hu,hv] at t ⊢

theorem bit {k : X → Nat} {v : ∀ x, Fin (k x) → Bool} {i : ∀ x, Fin (k x)}
    (z : Builds e n (fun x => vec (v x))) (w : Builds e n (fun x => (i x).val)) :
    Tests e n (fun x => v x (i x)) :=
  (z.atIndex w).congr (by intro; exact array_read ..)

theorem vector {k : X → Nat} (h : Builds e n k) (v : ∀ x, Fin (k x) → Bool)
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ i : ∀ y, Fin (k (p y)), Builds d m (fun y => (i y).val) →
      Tests d m (fun y => v (p y) (i y))) : Builds e n (fun x => vec (v x)) := by
  apply (maps (fun x => List.finRange (k x)) (fun _ => Fin.val)
    (fun x i => (v x i).toNat) (fins h).lst step).congr
  intro x
  simp [vec,array,List.finRange,Function.comp_def]

private theorem isCheck {op : X → SOp} (o : Builds e n (fun x => sName (op x))) :
    Tests e n (fun x => decide (op x = .checkReset)) :=
  (o.equal (constant 3)).congr (by intro x; dsimp only; cases op x <;> rfl)

private theorem tracking {op : X → SOp} {v w : X → Bool}
    (o : Builds e n (fun x => sName (op x))) (t : Tests e n v) (r : Tests e n w) :
    Tests e n (fun x => track (op x) (v x) (w x)) :=
  ((Tests.either (o.equal (constant 0)) (isCheck o)).either
    (t.both ((o.equal (constant 1)).either r.neg))).congr
    (by intro x; dsimp only; cases op x <;> cases v x <;> cases w x <;> rfl)

private theorem active {op : X → SOp} {v : X → Bool}
    (o : Builds e n (fun x => sName (op x))) (t : Tests e n v) :
    Builds e n (fun x => bName (activeOp (op x) (v x))) :=
  (o.mul (t.both (isCheck o).neg)).congr
    (by intro x; dsimp only; cases op x <;> cases v x <;> rfl)

abbrev state (F : Task) (a : F.V → Nat) (v : F.State) := pair (a v.1) (vec v.2)
abbrev reply (F : Task) (r : F.Response) := pair r.1.toNat (vec r.2)
abbrev edge (F : Task) (a : F.V → Nat) (b : F.U → Nat) (s : F.Edge) :=
  pair (state F a s.1) (pair (b s.2.1) (reply F s.2.2))

namespace Input
variable (t : Input e n F a b)
include t

theorem states : Presents e n (fun x => (F x).vertices') (fun x => state (F x) (a x)) :=
  t.vs.prod (vectors t.ns)

theorem replies : Presents e n (fun x => (F x).replies) (fun x => reply (F x)) :=
  bits.prod (vectors t.ns)

theorem edges : Presents e n (fun x => (F x).edges) (fun x => edge (F x) (a x) (b x)) :=
  t.states.prod (t.us.prod t.replies)

theorem beginAt (v : ∀ x, (F x).V) (i : Builds e n (fun x => a x (v x))) :
    Builds e n (fun x => state (F x) (a x) ((F x).beginAt (v x))) :=
  i.pair (vector t.ns (fun _ _ => true) (fun _ _ _ _ => constant 1))

theorem can (v : ∀ x, (F x).State) (u : ∀ x, (F x).U)
    (i : Builds e n (fun x => state (F x) (a x) (v x))) (j : Builds e n (fun x => b x (u x))) :
    Tests e n (fun x => (F x).can (v x) (u x)) := by
  apply Tests.both (t.legal id (fun z => z) _ u (fst i) j)
  apply everyTest _ (fun _ => Bool.toNat) _ bits.lst
  intro Y d m p h r w
  apply everyTest _ (fun _ => Fin.val) _ (h (fins t.ns).lst)
  intro Z g l q f c s
  have act := t.sop _ (h.comp f) _ _ _ c (f (h (fst i))) (f (h j)) (f w) s
  exact (isCheck act).neg.either (Tests.neg (bit (f (h (snd i))) s))

theorem move (v : ∀ x, (F x).State) (u : ∀ x, (F x).U) (r : ∀ x, (F x).Response)
    (i : Builds e n (fun x => state (F x) (a x) (v x))) (j : Builds e n (fun x => b x (u x)))
    (w : Builds e n (fun x => reply (F x) (r x))) :
    Builds e n (fun x => state (F x) (a x) ((F x).move (v x) (u x) (r x))) := by
  apply Builds.pair (t.next id (fun z => z) _ _ _ (fst i) j (fst w))
  apply vector t.ns
  intro Y d m p h c l
  exact tracking (t.sop p h _ _ _ c (h (fst i)) (h j) (h (fst w)) l)
    (bit (h (snd i)) l) (bit (h (snd w)) l)
end Input

section
variable {A : X → Type} [∀ x, DecidableEq (A x)] {L : ∀ x, Listing (A x)}
  {enc : ∀ x, A x → Nat} (ls : Presents e n L enc)
  (mask : ∀ x, A x → Bool) (z : Builds e n (fun x => row (L x) (fun s => (mask x s).toNat)))
include ls z

private theorem quiet (op : ∀ x, A x → BOp)
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ s : ∀ y, A (p y), Builds d m (fun y => enc (p y) (s y)) →
      Builds d m (fun y => bName (op (p y) (s y)))) :
    Tests e n (fun x => recQuiet (L x) (mask x) (op x)) := by
  have act (c : BOp) : Tests e n
      (fun x => someHit (L x) (mask x) (fun s => decide (op x s = c))) := by
    apply someTests (fun x => (L x).elems) enc _ ls.lst
    intro Y d m p h s i
    apply Tests.both ((ls.lift h).get i (h z))
    apply ((step p h s i).equal (constant (bName c))).congr
    intro y
    dsimp only
    cases op (p y) (s y) <;> cases c <;> rfl
  exact (act .clear).either (act .incrementCheck).neg

private theorem parity (pr : ∀ x, A x → Nat)
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ s : ∀ y, A (p y), Builds d m (fun y => enc (p y) (s y)) →
      Builds d m (fun y => pr (p y) (s y))) :
    Tests e n (fun x => recParity (L x) (mask x) (pr x)) := by
  apply someTests (fun x => (L x).elems) enc _ ls.lst
  intro Y d m p h s i
  have u := step p h s i
  apply Tests.both (Tests.both ((ls.lift h).get i (h z)) (u.parity.equal (constant 0)))
  apply everyTest (fun y => (L (p y)).elems) (fun y => enc (p y)) _ (h ls.lst)
  intro Z f k q g r j
  have l : Access e n f k (fun y => p (q y)) := h.comp g
  exact (Tests.neg ((ls.lift l).get j (l z))).either ((step _ l r j).le (g u))
end

theorem Input.objective (t : Input e n F a b) (z : ∀ x, (F x).Edge → Bool)
    (w : Builds e n (fun x => maskName (F x).arena (z x))) :
    Tests e n (fun x => (F x).objective (z x)) := by
  letI : ∀ x, DecidableEq (F x).Edge := fun x => Monitor.symEq (F x).arena
  have mask : Builds e n (fun x => row (F x).edges (fun s => (z x s).toNat)) := w
  unfold Task.objective
  apply Tests.both
  · apply everyTest _ (fun _ => Fin.val) _ (fins t.nb).lst
    intro Y d m p h c l
    apply quiet (t.edges.lift h) (fun y => z (p y)) (h mask)
    intro Z f k q g s j
    exact t.bop _ (h.comp g) _ _ _ _ (fst (fst j)) (fst (snd j))
      (fst (snd (snd j))) (g l)
  apply Tests.either
  · apply Tests.neg
    apply everyTest _ (fun _ => Fin.val) _ (fins t.ns).lst
    intro Y d m p h c l
    apply quiet (t.edges.lift h) (fun y => z (p y)) (h mask)
    intro Z f k q g s j
    exact active (t.sop _ (h.comp g) _ _ _ _ (fst (fst j)) (fst (snd j))
      (fst (snd (snd j))) (g l)) (bit (snd (fst j)) (g l))
  apply Tests.both
  · apply parity t.edges z mask
    intro Y d m p h s i
    exact t.sp p h _ _ _ (fst (fst i)) (fst (snd i)) (fst (snd (snd i)))
  · apply parity t.edges z mask
    intro Y d m p h s i
    exact t.bp p h _ _ _ (fst (fst i)) (fst (snd i)) (fst (snd (snd i)))

end Pilot.Tree
