import Cost.MachineSearch

/-! Compiling the bounded simulation to the numerical language of
Pilot. All subprograms preserve the registers below their output. -/
namespace Cost.Machine.Sim
open Pilot

variable {X : Type} {e : X → Store} {n : Nat}
  {a b c d f g x y j s m i prog z t : X → Nat} {test : X → Bool}

theorem branch (cond : Tests e n test) (u : Builds e n a) (v : Builds e n b) :
    Builds e n (fun r => if test r then a r else b r) := by
  apply ((cond.mul u).add (cond.neg.mul v)).congr
  intro r
  cases h : test r <;> simp [h]

theorem eqCase (x : Builds e n i) (k : Nat) (u : Builds e n a) (v : Builds e n b) :
    Builds e n (fun r => if i r = k then a r else b r) := by
  simpa only [decide_eq_true_eq] using branch (x.equal (constant k)) u v

theorem range (b : Builds e n m) : Listed e n (fun r => List.range (m r)) := by
  apply bounded (fun _ i => pack (List.range i)) b (constant 0)
  intro k _
  simp only [List.range_succ]
  apply Pilot.append (iter_acc k _)
  exact (iter_index k _).succ.pair (constant 0)

theorem rows (f : X → Nat → Nat) (b : Builds e n m)
    (elem : ∀ {Y : Type} {d : Y → Store} {k} (p : Y → X), Access e n d k p →
      ∀ i, Builds d k i → Builds d k (fun y => f (p y) (i y))) :
    Builds e n (fun r => rowCode (m r) (f r)) :=
  maps (fun r => List.range (m r)) (fun _ => id) f
    (by simpa using range b) (fun u h i a => elem u h i a)

theorem bits (b : Builds e n a) : Tests e n (fun r => bit (a r)) :=
  b.head.equal (constant 1)

theorem unary (v : Builds e n a) : Builds e n (fun r => unaryCode (a r)) := by
  have one : Builds e n (fun r => ones (a r)) := by
    apply bounded (fun _ i => ones i) v (constant 0)
    intro k _
    exact (constant 1).pair (iter_acc k _)
  exact one.pair (constant 0)

theorem tapes (o : Builds e n a) (idx : Builds e n i) (v : Builds e n b) :
    Builds e n (fun r => update (a r) (i r) (b r)) := by
  have left : Builds e n (fun r => leftCode (b r)) :=
    (v.tail.head.pair v.head).pair v.tail.tail
  have mark : Builds e n (fun r => markCode (b r)) :=
    ((constant 1).pair v.head.tail).pair v.tail
  have pop : Builds e n (fun r => popCode (b r)) :=
    branch (bits v.head) (v.head.tail.pair ((constant 0).pair v.tail)) v
  have next := eqCase o.head 0 left (eqCase o.head 1 mark (eqCase o.head 2 pop v))
  simpa only [update,decide_eq_true_eq] using branch (idx.equal o.tail.head) next v

theorem jumpPC (size : Builds e n m) (pc : Builds e n i)
    (o : Builds e n a) (v : Builds e n b) :
    Builds e n (fun r => jump (m r) (i r) (a r) (b r)) := by
  have rd := bits (v.atIndex o.tail.head).head
  have blank := branch (o.tail.head.succ.le size) (branch rd pc.succ o.tail.tail) o.tail.tail
  simpa only [jump,decide_eq_true_eq,Nat.succ_le_iff] using
    eqCase o.head 3 blank (eqCase o.head 4 o.tail.tail pc.succ)

theorem act (size : Builds e n m) (pc : Builds e n i)
    (o : Builds e n a) (v : Builds e n b) :
    Builds e n (fun r => applyCode (m r) (i r) (a r) (b r)) := by
  apply (jumpPC size pc o v).pair
  apply rows _ size
  intro Y d k p h f z
  exact tapes (h o) z ((h v).atIndex z)

theorem tick_build (size : Builds e n m) (p : Builds e n prog) (v : Builds e n z) :
    Builds e n (fun r => tick (m r) (prog r) (z r)) := by
  have move := act size v.head (p.atIndex v.head) v.tail
  simpa only [tick,decide_eq_true_eq,Nat.succ_le_iff] using branch (v.head.succ.le p.len) move v

theorem start_build (size : Builds e n m) (yy : Builds e n y)
    (jj : Builds e n j) (ss : Builds e n s) :
    Builds e n (fun r => beginCode (m r) (y r) (j r) (s r)) := by
  apply (constant 0).pair
  apply rows _ size
  intro Y d k p h f z
  exact unary (eqCase z 0 (h yy) (eqCase z 1 (h jj) (eqCase z 2 (h ss) (constant 0))))

theorem iterate_build (size : Builds e n m) (p : Builds e n prog)
    (v : Builds e n z) (num : Builds e n t) :
    Builds e n (fun r => iterate (tick (m r) (prog r)) (z r) (t r)) := by
  let seq := fun r => iterate (tick (m r) (prog r)) (z r)
  apply bounded seq num v
  intro k hk
  have access : Access e n (inputAt e n k t seq) (k+3) Sigma.fst := iter_access hk _
  exact tick_build (access size) (access p) (iter_acc k seq)

theorem try_build (xx : Builds e n x) (jj : Builds e n j)
    (tt : Builds e n t) (ss : Builds e n s) :
    Tests e n (fun r => tryOne (x r) (j r) (t r) (s r)) := by
  have state := iterate_build xx.head.head xx.head.tail
    (start_build xx.head.head xx.tail jj ss) tt
  exact (xx.head.tail.len.le state.head).both (bits (state.tail.atIndex (constant 3)).head)

theorem found_build (xx : Builds e n x) (jj : Builds e n j) (tt : Builds e n t) :
    Tests e n (fun r => found (x r) (j r) (t r)) := by
  have sum : Builds e n (fun r => total
      (fun a => (tryOne (x r) (j r) (t r) a).toNat) (t r + 1)) := by
    apply summation _ tt.succ
    intro k hk
    exact try_build (xx.lift hk) (jj.lift hk) (tt.lift hk) (idx e n k)
  simpa [found] using (sum.equal (constant 0)).neg

end Cost.Machine.Sim
