import Cost.PilotGrammar

namespace Cost.Computation.Grammar
open Pilot Index Syntax
variable {X : Type 1} {e : X → Store} {n : Nat}
    {k : X → Nat} {A B C : X → Type}
    {xs : ∀ x, List (A x)} {ys : ∀ x, List (B x)}
    {u : ∀ x, A x → Nat} {v : ∀ x, B x → Nat}

theorem pairs (f : ∀ x, A x → B x → Nat)
    (a : Listed e n (fun x => (xs x).map (u x))) (b : Listed e n (fun x => (ys x).map (v x)))
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (i : ∀ y, A (p y)) (j : ∀ y, B (p y)), Builds d m (fun y => u (p y) (i y)) →
      Builds d m (fun y => v (p y) (j y)) → Builds d m (fun y => f (p y) (i y) (j y))) :
    Listed e n (fun x => cross (f x) (xs x) (ys x)) := by
  apply (folds xs u (fun _ => pack)
    (fun x i zs => (ys x).map (f x i) ++ zs) (fun _ => []) a (constant 0) (by
      intro Y d m p h i zs hi acc
      apply Pilot.append _ acc
      apply maps _ _ _ (h b)
      intro Z c r q g j hj
      exact step _ (h.comp g) (fun z => i (q z)) j (g hi) hj)).congr
  intro x
  congr 1
  unfold cross
  dsimp only
  induction xs x <;> simp_all only [List.foldr_cons,List.foldr_nil,List.flatMap_cons,List.flatMap_nil]

def number (p : MSO Empty j) := pack (ordinary p)

def recs (h k : Nat) := (regular h k).map number
def entries (full : Bool) (h k : Nat) := (cost full h k).map code

theorem atoms (h : Builds e n k) :
    Listed e n (fun x => (natoms (k x)).map (fun i => (variableIndex i).val)) := by
  apply (Pilot.Tree.Joint.finite h).lst.congr
  intro x
  simp [natoms,variableIndex,Function.comp_def,Games.row,Listing.fin]

theorem single (h : Builds e n k) (op : Op) :
    Listed e n (fun x => (natoms (k x)).map (fun i =>
      pack [atom op (k x) (variableIndex i).val])) := by
  apply maps _ _ _ (atoms h)
  intro Y d m p inc i a
  exact ((constant op.tag).pair ((inc h).pair a)).succ.pair (constant 0)

theorem double (h : Builds e n k) (op : Op) :
    Listed e n (fun x => cross (fun i j =>
      pack [atom op (k x) (pair (variableIndex i).val (variableIndex j).val)])
        (natoms (k x)) (natoms (k x))) := by
  apply pairs _ (atoms h) (atoms h)
  intro Y d m p inc i j a b
  exact ((constant op.tag).pair ((inc h).pair (a.pair b))).succ.pair (constant 0)

theorem pre (h : Builds e n k) (op : Op) (a : Listed e n (fun x => (xs x).map (u x))) :
    Listed e n (fun x => (xs x).map (fun i => pair (token op (k x)+1) (u x i))) := by
  apply maps _ _ _ a
  intro Y d m p inc i v
  exact ((constant op.tag).pair (inc h)).succ.pair v

theorem joined (h : Builds e n k) (op : Op) (w : ∀ x, A x → List Nat)
    (a : Listed e n (fun x => (xs x).map (fun i => pack (w x i)))) :
    Listed e n (fun x => cross (fun i j => pack (token op (k x) :: (w x i ++ w x j)))
      (xs x) (xs x)) := by
  apply pairs _ a a
  intro Y d m p inc i j q r
  exact ((constant op.tag).pair (inc h)).succ.pair (Pilot.append q r)

theorem cross_map {D E F G : Type} (f : D → E → F) (a : List D) (b : List E) (g : F → G) :
    (cross f a b).map g = cross (fun x y => g (f x y)) a b := by
  simp [cross,List.map_flatMap,Function.comp_def]

theorem regular_step {j : X → Nat} (h : Builds e n k)
    (a : Listed e n (fun x => recs (j x) (k x)))
    (b : Listed e n (fun x => recs (j x) (k x+1))) :
    Listed e n (fun x => recs (j x+1) (k x)) := by
  simp only [recs,regular,regularStep,List.map_append,List.map_map,cross_map]
  have first : Listed e n (fun x => [pack [atom .bot (k x) 0]]) :=
    (((constant Op.bot.tag).pair (h.pair (constant 0))).succ.pair (constant 0)).succ.pair (constant 0)
  exact Pilot.append (Pilot.append (Pilot.append (Pilot.append (Pilot.append (Pilot.append
    (Pilot.append (Pilot.append (Pilot.append first (single h .root)) (single h .singleton))
    (double h .subset)) (double h (.child false))) (double h (.child true)))
    (pre h .neg a)) (joined h .disj (fun _ => ordinary) a))
    (joined h .conj (fun _ => ordinary) a)) (pre h .ex b)

theorem cost_step (full : Bool) {j : X → Nat} (h : Builds e n k)
    (a : Listed e n (fun x => recs (j x) (k x)))
    (b : Listed e n (fun x => entries full (j x) (k x)))
    (c : Listed e n (fun x => entries full (j x) (k x+1))) :
    Listed e n (fun x => entries full (j x+1) (k x)) := by
  simp only [entries,cost,costStep,List.map_append,List.map_map,cross_map]
  refine Pilot.append (Pilot.append (Pilot.append (Pilot.append (pre h .plain a)
    (single h .size)) (joined h .disj (fun _ => word) b))
      (joined h .conj (fun _ => word) b)) ?_
  cases full with
  | false => exact constant 0
  | true =>
    simp only [ite_true,List.map_append,List.map_map]
    exact Pilot.append (pre h .ex c) (pre h .all c)

end Cost.Computation.Grammar
