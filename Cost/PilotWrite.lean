import Cost.PilotComplement
import Cost.ProjectionFixedCap

namespace Cost.Computation
open Index Pilot Pilot.Tree.Joint Pilot.Games
open Cost.Projection Cost.Projection.Effective

variable {X : Type 1} {e : X → Store} {n : Nat} {l : Nat}
    {A : X → Aut l}

theorem filtered {U : X → Type} (L : ∀ x, Listing (U x)) (name : ∀ x, U x → Nat)
    (vs : Presents e n L name) (f : ∀ x, U x → Bool)
    (test : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ a : ∀ y, U (p y), Builds d m (fun y => name (p y) (a y)) →
      Tests d m (fun y => f (p y) (a y))) :
    Listed e n (fun x => ((L x).elems.filter (f x)).map (name x)) := by
  apply (folds (fun x => (L x).elems) name (fun _ => pack)
    (fun x a xs => if f x a then name x a :: xs else xs) (fun _ => [])
    vs.lst (constant 0) (by
      intro Y d m p b z xs v u
      let g := test p b z v
      apply ((g.ite (constant 1) (v.succ.pair u)).add (g.ite (constant 0) u)).congr
      intro y
      cases eq : f (p y) (z y) <;> simp [pack,eq])).congr
  intro x
  congr 1
  dsimp only
  induction (L x).elems with
  | nil => rfl
  | cons a xs ih => cases h : f x a <;> simp [h,ih]

theorem write (A : X → Aut l) (sz : Builds e n (fun x => (A x).states))
    (start : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ q : ∀ y, Fin (A (p y)).states, Builds d m (fun y => (q y).val) →
      Tests d m (fun y => (A (p y)).initial (q y)))
    (color : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ q : ∀ y, Fin (A (p y)).states, Builds d m (fun y => (q y).val) →
      Builds d m (fun y => (A (p y)).priority (q y)))
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (a : Y → Fin l) (q u v : ∀ y, Fin (A (p y)).states), Builds d m (fun y => (a y).val) →
      Builds d m (fun y => (q y).val) → Builds d m (fun y => (u y).val) →
      Builds d m (fun y => (v y).val) →
      Tests d m (fun y => (A (p y)).delta (a y) (q y) (u y) (v y))) :
    Builds e n (fun x => table (Table.write (A x))) := by
  have vs := finite sz
  have ts := vs.prod ((finite (constant l)).prod (vs.prod vs))
  apply (constant l).pair
  apply sz.pair
  apply (filtered _ _ vs (fun x => (A x).initial) start).pair
  apply Builds.pair
  · apply (maps (fun x => List.finRange (A x).states) (fun _ => Fin.val)
      (fun x => (A x).priority) vs.lst color).congr
    intro x
    simp [Table.write,List.finRange,List.map_ofFn,Function.comp_def,Vector.toList_ofFn]
  · apply filtered _ (fun _ => tuple) ts
    intro Y d m p h z t
    have q := t.head
    have a := t.tail.head
    have i := t.tail.tail.head
    have j := t.tail.tail.tail
    simp only [tuple,head,tail,select_pair] at q a i j
    exact step p h _ _ _ _ a q i j

theorem project {B : X → Table (Code.pairLetters l).elems.length}
    (tb : Builds e n (fun x => table (B x))) :
    Builds e n (fun x => table (Table.write (forgetBit (B x).read))) := by
  apply write _ (Pilot.Finite.countStates tb)
  · intro Y d m p h q t
    change ∀ y, Fin (B (p y)).states at q
    apply ((h tb).tail.tail.head.lookup t).congr
    intro y
    simp [forgetBit,table,tail,head,select_pair,lookup_eq,Table.read,List.mem_map,Fin.val_inj]
  · intro Y d m p h q t
    change ∀ y, Fin (B (p y)).states at q
    apply ((h tb).tail.tail.tail.head.atIndex t).congr
    intro y
    simp only [table,tail,head,select_pair]
    rw [priority_eq _ _ (by simp),Vector.getElem_toList]
    rfl
  · intro Y d m p h a q i j ha hq hi hj
    change ∀ y, Fin (B (p y)).states at q i j
    have one (b : Bool) : Tests d m (fun y =>
        (B (p y)).read.delta ((Code.pairLetters l).code (a y,b)) (q y) (i y) (j y)) := by
      have letter := finite_switch a ha (fun x _ => ((Code.pairLetters l).code (x,b)).val)
        (fun _ => constant _)
      apply ((h tb).tail.tail.tail.tail.lookup (hq.pair (letter.pair (hi.pair hj)))).congr
      intro y
      simp only [table,tail,select_pair,lookup_eq]
      change (decide (tuple (q y,(Code.pairLetters l).code (a y,b),i y,j y) ∈
        (B (p y)).transitions.map tuple)).toNat = _
      simp [Table.read,List.mem_map,tuple_eq]
    exact (one false).either (one true)

end Cost.Computation
