import Cost.PilotBoolean

namespace Cost.Computation
open Index Index.Factor Pilot Pilot.Tree.Joint Pilot.Games

private instance (k : Nat) : DecidableEq (Bits k) := (Listing.fin k).decFunc

private def addBit {k : Nat} (a : Fin (count k)) (b : Bool) : Fin (count (k+1)) :=
  (letters (k+1)).code (Fin.cases b ((letters k).read a))

private theorem array_cons {k : Nat} (b : Bool) (a : Bits k) :
    array Bool.toNat (Fin.cases b a) = pair (b.toNat+1) (array Bool.toNat a) := by
  simp [array,List.ofFn_succ,pack]

variable {X : Type 1} {e : X → Store} {n : Nat} {k : X → Nat}

private theorem addBit_build (hk : Builds e n k) (a : ∀ x, Fin (count (k x)))
    (va : Builds e n (fun x => (a x).val)) (b : Bool) :
    Builds e n (fun x => (addBit (a x) b).val) := by
  have name : Builds e n (fun x => array Bool.toNat ((letters (k x)).read (a x))) := by
    apply ((present hk).lst.atIndex va).congr
    intro x
    rw [row,priority_eq _ _ (by simp),List.getElem_map]
    rfl
  apply (present hk.succ).index
  exact ((constant (b.toNat+1)).pair name).congr (by intro x; exact (array_cons ..).symm)

private def projection {k : Nat} (A : Aut (count (k+1))) : Aut (count k) where
  states := A.states
  initial := A.initial
  priority := A.priority
  delta a q i j := A.delta (addBit a false) q i j || A.delta (addBit a true) q i j

private theorem projection_iff {k : Nat} (A : Aut (count (k+1))) (t : InputTree (count k)) :
    (projection A).accepts t ↔ ∃ s : Addr → Bool, A.accepts (fun u => addBit (t u) (s u)) := by
  constructor
  · rintro ⟨ρ,⟨init,step⟩,par⟩
    let s (u : Addr) := !(A.delta (addBit (t u) false) (ρ u)
      (ρ (u ++ [false])) (ρ (u ++ [true])))
    refine ⟨s,ρ,⟨init,?_⟩,par⟩
    intro u
    rcases Bool.or_eq_true_iff.mp (step u) with f | g
    · simp only [s,f,Bool.not_true]
    · cases h : A.delta (addBit (t u) false) (ρ u)
        (ρ (u ++ [false])) (ρ (u ++ [true])) <;> simp [s,h,g]
  · rintro ⟨s,ρ,⟨init,step⟩,par⟩
    refine ⟨ρ,⟨init,?_⟩,par⟩
    intro u
    apply Bool.or_eq_true_iff.mpr
    cases h : s u
    · exact .inl (h ▸ step u)
    · exact .inr (h ▸ step u)

private theorem projection_build (hk : Builds e n k) {A : ∀ x, Table (count (k x+1))}
    (ta : Builds e n (fun x => table (A x))) :
    Builds e n (fun x => table (Table.write (projection (A x).read))) := by
  apply writeVar _ (size (present hk).lst) (Pilot.Finite.countStates ta)
  · intro Y d m p h q t
    change ∀ y, Fin (A (p y)).states at q
    apply ((h ta).tail.tail.head.lookup t).congr
    intro y
    simp [projection,table,tail,head,select_pair,lookup_eq,Table.read,List.mem_map,Fin.val_inj]
  · intro Y d m p h q t
    change ∀ y, Fin (A (p y)).states at q
    apply ((h ta).tail.tail.tail.head.atIndex t).congr
    intro y
    simp only [table,tail,head,select_pair]
    rw [priority_eq _ _ (by simp),Vector.getElem_toList]
    rfl
  · intro Y d m p h a q i j va vq vi vj
    change ∀ y, Fin (A (p y)).states at q i j
    have one (b : Bool) : Tests d m (fun y =>
        (A (p y)).read.delta (addBit (a y) b) (q y) (i y) (j y)) := by
      have v := addBit_build (h hk) a va b
      apply ((h ta).tail.tail.tail.tail.lookup (vq.pair (v.pair (vi.pair vj)))).congr
      intro y
      simp only [table,tail,select_pair,lookup_eq]
      change (decide (tuple (q y,addBit (a y) b,i y,j y) ∈ (A (p y)).transitions.map tuple)).toNat = _
      simp [Table.read,List.mem_map,tuple_eq]
    exact (one false).either (one true)

theorem Lang.ex (hk : Builds e n k) {R : ∀ x, Track (k x+1) → Prop}
    (r : Lang e n R) : Lang e n (fun x t => ∃ s, R x (cons t s)) := by
  obtain ⟨A,a,h⟩ := r
  refine ⟨fun x => Table.write (projection (A x).read),projection_build hk a,?_⟩
  intro x t
  rw [← Table.accepts_iff,Table.read_write,projection_iff]
  apply exists_congr
  intro s
  rw [Table.accepts_iff,h]
  have eq : read (fun u => addBit (t u) (s u)) = cons (read t) s := by
    funext u
    exact (letters (k x+1)).read_code _
  rw [eq]

theorem Lang.all (hk : Builds e n k) {R : ∀ x, Track (k x+1) → Prop}
    (r : Lang e n R) : Lang e n (fun x t => ∀ s, R x (cons t s)) :=
  (r.neg.ex hk).neg.congr (by
    classical
    intro x t
    simp)

end Cost.Computation

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Cost.Computation.writeVar, ``Cost.Computation.Lang.or,
      ``Cost.Computation.Lang.neg, ``Cost.Computation.Lang.and,
      ``Cost.Computation.Lang.ex, ``Cost.Computation.Lang.all] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
