import Cost.PilotWrite

namespace Cost.Computation
open Index Pilot Pilot.Tree.Joint Pilot.Games
variable {X : Type 1} {e : X → Store} {n : Nat} {l : X → Nat}

theorem writeVar (A : ∀ x, Aut (l x)) (ll : Builds e n l) (sz : Builds e n (fun x => (A x).states))
    (start : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ q : ∀ y, Fin (A (p y)).states, Builds d m (fun y => (q y).val) →
      Tests d m (fun y => (A (p y)).initial (q y)))
    (color : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ q : ∀ y, Fin (A (p y)).states, Builds d m (fun y => (q y).val) →
      Builds d m (fun y => (A (p y)).priority (q y)))
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (a : ∀ y, Fin (l (p y))) (q u v : ∀ y, Fin (A (p y)).states), Builds d m (fun y => (a y).val) →
      Builds d m (fun y => (q y).val) → Builds d m (fun y => (u y).val) →
      Builds d m (fun y => (v y).val) →
      Tests d m (fun y => (A (p y)).delta (a y) (q y) (u y) (v y))) :
    Builds e n (fun x => table (Table.write (A x))) := by
  have vs := finite sz
  have ts := vs.prod ((finite ll).prod (vs.prod vs))
  apply ll.pair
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

end Cost.Computation
