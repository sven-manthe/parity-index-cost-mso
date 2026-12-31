import PilotGame
import Index.Limit.Muller

/-! Composition for finite domains with arbitrary names. The names
must distinguish elements but the enumeration itself may repeat. -/
namespace Pilot.Games
open Index Index.Pair

variable {X Y : Type 1} {e : X → Store} {n : Nat}
    {d : Y → Store} {m : Nat} {p : Y → X}
    {A B : X → Type} {L : ∀ x, Listing (A x)} {R : ∀ x, Listing (B x)}
    {enc : ∀ x, A x → Nat} {out : ∀ x, B x → Nat}

structure Presents (e : X → Store) (n : Nat) {A : X → Type}
    (L : ∀ x, Listing (A x)) (enc : ∀ x, A x → Nat) : Prop where
  inj : ∀ x, Function.Injective (enc x)
  lst : Builds e n (fun x => row (L x) (enc x))

theorem Presents.lift (t : Presents e n L enc) (h : Access e n d m p) :
    Presents d m (fun y => L (p y)) (fun y => enc (p y)) :=
  ⟨fun _ => t.inj _, h t.lst⟩

theorem row_inj {A B : Type} [DecidableEq A] (l : Listing A) (f : B → Nat)
    (inj : Function.Injective f) :
    Function.Injective (fun g : A → B => row l (fun x => f (g x))) := by
  intro g h eq
  funext x
  apply inj
  have t := congrArg (fun z => priority z (number l x)) eq
  simpa only [read_row] using t

private theorem idx_fold {A : Type} [DecidableEq A] (l : List A) (a : A) :
    l.foldr (fun b n => if b = a then 0 else n+1) 0 = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons,ih,List.idxOf_cons]
    by_cases h : a = b <;> simp [h,Ne.symm]

theorem Presents.index [∀ x, DecidableEq (A x)] (t : Presents e n L enc)
    {a : ∀ x, A x} (v : Builds e n (fun x => enc x (a x))) :
    Builds e n (fun x => number (L x) (a x)) := by
  have b := folds (fun x => (L x).elems) enc (fun _ => id)
    (fun x z i => if z = a x then 0 else i+1) (fun _ => 0) t.lst (constant 0) (by
      intro Y d m p h z w r u
      apply (((constant 1).sub (r.equal (h v))).mul u.succ).congr
      intro y
      dsimp only
      by_cases eq : z y = a (p y)
      · simp [eq]
      · have ne : enc (p y) (z y) ≠ enc (p y) (a (p y)) := fun e => eq (t.inj _ e)
        simp [eq,ne])
  exact b.congr (by intro x; exact idx_fold _ _)

theorem Presents.get [∀ x, DecidableEq (A x)] (t : Presents e n L enc)
    {a : ∀ x, A x} (v : Builds e n (fun x => enc x (a x))) {w : ∀ x, A x → Nat}
    (r : Builds e n (fun x => row (L x) (w x))) :
    Builds e n (fun x => w x (a x)) :=
  (r.atIndex (t.index v)).congr (by intro; exact read_row ..)

theorem Presents.func [∀ x, DecidableEq (A x)]
    (t : Presents e n L enc) (u : Presents e n R out) :
    Presents e n (fun x => (L x).func (R x))
      (fun x f => row (L x) (fun a => out x (f a))) := by
  refine ⟨fun x => row_inj _ _ (u.inj x),?_⟩
  let src (x : X) := Enumeration.functions (R x).elems (L x).elems.length
  have a := arrays (fun x => (R x).elems) out u.lst (size t.lst)
  simp only [row,Listing.func,Listing.arr,List.map_map,Function.comp_def]
  apply maps src (fun x => array (out x)) _ a
  intro Y d m p h z v
  apply maps (fun y => (L (p y)).elems) (fun y => enc (p y)) _ (h t.lst)
  intro Z c k g b y w
  have idx := ((t.lift h).lift b).index w
  exact ((b v).atIndex idx).congr (by intro; exact array_read ..)


theorem Presents.prod (t : Presents e n L enc) (u : Presents e n R out) :
    Presents e n (fun x => (L x).prod (R x))
      (fun x a => pair (enc x a.1) (out x a.2)) := by
  constructor
  · intro x a b h
    obtain ⟨l,r⟩ := pair_eq.mp h
    exact Prod.ext (t.inj _ l) (u.inj _ r)
  apply (folds (fun x => (L x).elems) enc (fun _ => pack)
    (fun x z l => (R x).elems.map (fun v => pair (enc x z) (out x v)) ++ l)
    (fun _ => []) t.lst (constant 0) (by
      intro Y d m p h z w r v
      apply append _ v
      exact maps (fun y => (R (p y)).elems) (fun y => out (p y)) _ (h u.lst)
        (fun _ b _ c => (b r).pair c))).congr
  intro x
  simp only [row,Listing.prod,List.map_flatMap,List.map_map,Function.comp_def]
  congr 1
  induction (L x).elems <;> simp_all only [List.flatMap_cons,List.foldr_cons,
    List.foldr_nil,List.flatMap_nil]

theorem range {g : X → Nat} (a : Builds e n g) :
    Listed e n (fun x => List.range (g x)) := by
  apply bounded (fun _ i => pack (List.range i)) a (constant 0)
  intro k _
  simp only [List.range_succ]
  apply append (iter_acc k _)
  exact (iter_index k _).succ.pair (constant 0)

theorem finRange_vals (m : Nat) :
    (List.finRange m).map Fin.val = List.range m := by
  apply List.ext_getElem (by simp)
  intro i h j
  simp

/-- Sufficient local hypotheses for compiling an arbitrary family of
games. The family need not be supplied as an already tabulated game. -/
theorem prepare {G : X → FiniteGame} {a : ∀ x, (G x).V → Nat}
    {b : ∀ x, (G x).U → Nat} {c : ∀ x, (G x).D → Nat}
    (vs : Presents e n (fun x => (G x).vertices) a)
    (us : Presents e n (fun x => (G x).moves) b)
    (ds : Presents e n (fun x => (G x).dirs) c)
    (pri : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ i (v : ∀ y, (G (p y)).V), Builds d m (fun y => a (p y) (v y)) →
      Builds d m (fun y => (G (p y)).pr i (v y)))
    (legal : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (v : ∀ y, (G (p y)).V) (u : ∀ y, (G (p y)).U),
      Builds d m (fun y => a (p y) (v y)) → Builds d m (fun y => b (p y) (u y)) →
      Tests d m (fun y => (G (p y)).legal (v y) (u y)))
    (next : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (v : ∀ y, (G (p y)).V) (u : ∀ y, (G (p y)).U) (r : ∀ y, (G (p y)).D),
      Builds d m (fun y => a (p y) (v y)) → Builds d m (fun y => b (p y) (u y)) →
      Builds d m (fun y => c (p y) (r y)) →
      Builds d m (fun y => a (p y) ((G (p y)).next (v y) (u y) (r y)))) :
    Given e n G := by
  constructor
  · exact maps (fun x => (G x).vertices.elems) a _ vs.lst
      (fun _ h _ i => (vs.lift h).index i)
  · exact maps (fun x => (G x).moves.elems) b _ us.lst
      (fun _ h _ i => (us.lift h).index i)
  · simp only [finRange_vals]
    exact range (size ds.lst)
  · unfold legalCode row
    apply maps _ a _ vs.lst
    intro Y d m p h v i
    apply maps _ (fun y => b (p y)) _ (h us.lst)
    intro Z f k q l u j
    exact legal _ (h.comp l) _ _ (l i) j
  · unfold nextCode row
    apply maps _ a _ vs.lst
    intro Y d m p h v i
    apply maps _ (fun y => b (p y)) _ (h us.lst)
    intro Z f k q l u j
    apply maps _ (fun z => c (p (q z))) _ (l (h ds.lst))
    intro W s t r o z w
    have access : Access e n s t (fun w => p (q (r w))) := h.comp (l.comp o)
    exact (vs.lift access).index (next _ access _ _ _ (o (l i)) (o j) w)
  · intro i
    exact maps (fun x => (G x).vertices.elems) a _ vs.lst
      (fun p h => pri p h i)

end Pilot.Games


namespace Pilot.Games
open Index Index.Limit Index.Limit.Monitor

def maskName (F : Arena) (m : Mask F) := row (symbols F) (fun s => (m s).toNat)
def stateName (F : Arena) (s : State F) :=
  pair (row (masks F) (fun m => maskName F (s.1 m))) (maskName F s.2)

/-- The domain of the parity product is computable uniformly from
the three underlying lists, including repeated entries. -/
theorem product_vertices {X : Type 1} {e : X → Store} {n : Nat}
    (F : X → Arena) {a : ∀ x, (F x).V → Nat}
    {b : ∀ x, (F x).U → Nat} {c : ∀ x, (F x).D → Nat}
    (v : Presents e n (fun x => (F x).vertices) a)
    (u : Presents e n (fun x => (F x).moves) b)
    (d : Presents e n (fun x => (F x).dirs) c) :
    Presents e n (fun x => (product (F x)).vertices)
      (fun x y => pair (a x y.1) (stateName (F x) y.2)) := by
  letI : ∀ x, DecidableEq ((F x).Sym) := fun x => symEq (F x)
  letI : ∀ x, DecidableEq (Mask (F x)) := fun x => (symbols (F x)).decFunc
  have bools : Presents e n (fun _ => Listing.bool) (fun _ => Bool.toNat) :=
    ⟨by intro x i j; cases i <;> cases j <;> simp,constant _⟩
  have ss : Presents e n (fun x => symbols (F x))
      (fun x y => pair (a x y.1) (pair (b x y.2.1) (c x y.2.2))) :=
    v.prod (u.prod d)
  have mm : Presents e n (fun x => masks (F x)) (fun x => maskName (F x)) :=
    ss.func bools
  exact v.prod ((mm.func mm).prod mm)

end Pilot.Games

#print axioms Pilot.Games.prepare
#print axioms Pilot.Games.product_vertices

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Games.prepare, ``Pilot.Games.product_vertices] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
