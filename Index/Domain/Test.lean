import Index.Domain.Paths

/-! Effective tests for the two return patterns of Appendix B.
The input gives the retained transitions, variable flags and colors.
The two children of a transition remain distinct choices even when
their target states agree. -/
namespace Index.Domain
open Factor Round
variable {n : Nat}

private abbrev Graph (n : Nat) := Fin n → Fin n → Bool

private inductive Walk (E : Graph n) : Fin n → Fin n → Prop
  | refl (x) : Walk E x x
  | step {x y z} : E x y → Walk E y z → Walk E x z

namespace Walk
variable (E : Graph n) (y : Fin n)

/-- Compute the predecessors of y, including y itself, in k rounds. -/
private def preds : Nat → List (Fin n)
  | 0 => [y]
  | k+1 =>
    let s := preds k
    (List.finRange n).filter fun x => s.contains x || s.any (E x)

private theorem next (k : Nat) (x : Fin n) :
    x ∈ preds E y (k+1) ↔ x ∈ preds E y k ∨ ∃ z, z ∈ preds E y k ∧ E x z := by
  simp [preds,List.mem_finRange]

private theorem incl (k : Nat) : preds E y k ⊆ preds E y (k+1) :=
  fun {_} h => (next E y k _).mpr (.inl h)

private theorem unique (k : Nat) : (preds E y k).Nodup := by
  cases k
  · simp [preds]
  · exact List.Pairwise.filter _ (List.nodup_finRange n)

private theorem root (k : Nat) : y ∈ preds E y k := by
  induction k with
  | zero => simp [preds]
  | succ k ih => exact incl E y k ih

private theorem fixed : preds E y (n+1) ⊆ preds E y n := by
  have stable (k) (h : preds E y (k+1) ⊆ preds E y k) :
      preds E y (k+2) ⊆ preds E y (k+1) := by
    intro x hx
    rcases (next E y _ _).mp hx with done|⟨z,hz,e⟩
    · exact done
    exact (next E y k _).mpr (.inr ⟨z,h hz,e⟩)
  have grows (k : Nat) (h : ¬preds E y (k+1) ⊆ preds E y k) :
      k+1 ≤ (preds E y k).length := by
    induction k with
    | zero => simp [preds]
    | succ k ih =>
      have bad : ¬preds E y (k+1) ⊆ preds E y k := fun s => h (stable _ s)
      specialize ih bad
      have new : ∃ z, z ∈ preds E y (k+1) ∧ z ∉ preds E y k := by
        apply Classical.byContradiction
        exact fun no => bad fun {z} hz => Classical.byContradiction fun t => no ⟨z,hz,t⟩
      obtain ⟨z,hz,fresh⟩ := new
      have nd := List.nodup_cons.mpr ⟨fresh,unique E y k⟩
      exact Nat.le_trans (Nat.succ_le_succ ih)
        (nd.length_le_of_subset (List.cons_subset.mpr ⟨hz,incl E y k⟩))
  apply Classical.byContradiction
  intro bad
  have le := (unique E y n).length_le_of_subset
    (show preds E y n ⊆ List.finRange n from fun {_} _ => List.mem_finRange _)
  rw [List.length_finRange] at le
  exact Nat.not_succ_le_self n (Nat.le_trans (grows n bad) le)

private def test (E : Graph n) (x y : Fin n) : Bool := (preds E y n).contains x

private theorem test_iff {E : Graph n} {x y : Fin n} :
    test E x y ↔ Walk E x y := by
  rw [test,List.contains_iff_mem]
  constructor
  · have sound (k : Nat) (z : Fin n) (h : z ∈ preds E y k) : Walk E z y := by
      induction k generalizing z with
      | zero => simp [preds] at h; exact h ▸ .refl _
      | succ k ih =>
        rcases (next E y k z).mp h with old|⟨w,hw,e⟩
        · exact ih _ old
        · exact .step e (ih _ hw)
    exact sound n x
  · intro h
    induction h with
    | refl => exact root _ _ _
    | step e _ ih => exact fixed _ _ ((next _ _ _ _).mpr (.inr ⟨_,ih,e⟩))

private theorem segment {E : Graph n} (q : Nat → Fin n) (i j : Nat) (le : i ≤ j)
    (edges : ∀ h, i ≤ h → h < j → E (q h) (q (h+1))) :
    Walk E (q i) (q j) := by
  induction gap : j-i generalizing i with
  | zero => rw [show i = j by omega]; exact .refl _
  | succ k ih =>
    exact .step (edges i (Nat.le_refl _) (by omega))
      (ih (i+1) (by omega) (fun h a b => edges h (by omega) b) (by omega))

/-- Prepending a path preserves a visit, including a visit at the endpoint. -/
private theorem extend {E : Graph n} {x y z : Fin n} (a : Walk E x y)
    (q : Nat → Fin n) (k : Nat) (start : q 0 = y) (last : q k = z)
    (edge : ∀ h, h < k → E (q h) (q (h+1))) :
    ∃ (r : Nat → Fin n) (m : Nat), r 0 = x ∧ r m = z ∧
      (∃ h, h ≤ m ∧ r h = y) ∧ ∀ h, h < m → E (r h) (r (h+1)) := by
  induction a with
  | refl => exact ⟨q,k,start,last,⟨0,Nat.zero_le _,start⟩,edge⟩
  | @step i j r e _ ih =>
    obtain ⟨p,m,first,final,⟨h,le,atH⟩,edges⟩ := ih start
    refine ⟨fun s => Nat.casesOn s i p,m+1,rfl,final,⟨h+1,by omega,atH⟩,?_⟩
    rintro (_|h) lt
    · exact show E i (p 0) by rw [first]; exact e
    · exact edges h (by omega)

private theorem join {E : Graph n} {x y z : Fin n} (a : Walk E x y) (b : Walk E y z) :
    ∃ (q : Nat → Fin n) (k : Nat), q 0 = x ∧ q k = z ∧
      (∃ h, h ≤ k ∧ q h = y) ∧ ∀ h, h < k → E (q h) (q (h+1)) := by
  obtain ⟨q,k,start,last,_,edge⟩ := extend b (fun _ => z) 0 rfl rfl (by omega)
  exact extend a q k start last edge
end Walk

structure Input (n : Nat) where
  transition : Fin n → Fin n → Fin n → Bool
  variableState : Fin n → Bool
  color : Fin n → Nat

namespace Input
variable (I : Input n)

def schema : Schema n where
  T x l r := I.transition x l r
  V x := I.variableState x
  color := I.color

def edge (x y : Fin n) : Bool :=
  I.variableState x && I.variableState y &&
    (List.finRange n).any (fun z => I.transition x y z || I.transition x z y)

theorem edge_iff (x y : Fin n) : I.edge x y ↔ I.schema.Edge x y := by
  simp [edge,Schema.Edge,schema,List.mem_finRange,and_assoc]

def reachable (x y : Fin n) : Bool := Walk.test I.edge x y

theorem reachable_iff (x y : Fin n) : I.reachable x y ↔ I.schema.Reach x y := by
  rw [reachable,Walk.test_iff]
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | step e _ ih => exact .step ((I.edge_iff ..).mp e) ih
  · intro h
    induction h with
    | refl => exact .refl _
    | step e _ ih => exact .step ((I.edge_iff ..).mpr e) ih

private def small (e : Nat) (x y : Fin n) : Bool :=
  I.edge x y && decide (I.color x ≤ e)

private theorem small_iff (e : Nat) (x y : Fin n) :
    I.small e x y ↔ I.schema.Edge x y ∧ I.schema.color x ≤ e := by
  simp [small,edge_iff,schema]

/-- The selected edge followed by paths through a vertex p of even
color and back to the source, without exceeding the color of p. -/
def evenReturn (x y : Fin n) : Bool :=
  (List.finRange n).any fun p =>
    let e := I.color p
    decide (e % 2 = 0) && I.small e x y &&
      Walk.test (I.small e) y p && Walk.test (I.small e) p x

theorem evenReturn_iff (x y : Fin n) : I.evenReturn x y ↔ I.schema.Even x y := by
  simp only [evenReturn,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq,Walk.test_iff]
  constructor
  · rintro ⟨p,⟨⟨par,first⟩,yp⟩,px⟩
    obtain ⟨q,k,start,last,⟨h,hk,hit⟩,edge⟩ := Walk.join yp px
    let r : Nat → Fin n := fun i => Nat.casesOn i x q
    refine ⟨r,0,k+1,I.color p,by omega,rfl,start,last,par,?_,?_⟩
    · by_cases inside : h < k
      · exact ⟨h+1,Nat.zero_le _,by omega,congrArg I.color hit⟩
      -- A maximum reached only at the final copy is present at the start.
      have same : x = p := last.symm.trans ((congrArg q (show k = h by omega)).trans hit)
      exact ⟨0,Nat.zero_le _,by omega,congrArg I.color same⟩
    · rintro (_|j) _ lt
      · apply (I.small_iff (I.color p) x (q 0)).mp
        rw [start]
        exact first
      · exact (I.small_iff ..).mp (edge j (by omega))
  · rintro ⟨q,i,j,e,lt,start,child,last,par,⟨h,lo,hi,hit⟩,edge⟩
    have peak : ∃ t, i+1 ≤ t ∧ t ≤ j ∧ I.color (q t) = e := by
      by_cases eq : i = h
      · refine ⟨j,lt,Nat.le_refl _,?_⟩
        rw [last,← start,eq]
        exact hit
      · exact ⟨h,by omega,by omega,hit⟩
    obtain ⟨t,a,b,atT⟩ := peak
    have bounded (k) (ik : i ≤ k) (kj : k < j) : I.small e (q k) (q (k+1)) :=
      (I.small_iff ..).mpr (edge _ ik kj)
    refine ⟨q t,?_⟩
    rw [atT]
    refine ⟨⟨⟨par,?_⟩,?_⟩,?_⟩
    · rw [← start,← child]
      exact bounded _ (Nat.le_refl _) lt
    · rw [← child]
      exact Walk.segment q _ _ a (fun k u v => bounded k (by omega) (by omega))
    · rw [← last]
      exact Walk.segment q _ _ b (fun k u v => bounded k (by omega) v)

def noDouble : Bool :=
  (List.finRange n).all fun x => (List.finRange n).all fun l => (List.finRange n).all fun r =>
    !(I.transition x l r && I.evenReturn x l && I.evenReturn x r)

def noMixed : Bool :=
  (List.finRange n).all fun x => (List.finRange n).all fun l => (List.finRange n).all fun r =>
    !(I.transition x l r &&
      ((I.evenReturn x l && I.variableState r && I.reachable r x) ||
       (I.evenReturn x r && I.variableState l && I.reachable l x)))

theorem noDouble_iff : I.noDouble ↔ I.schema.NoDouble := by
  simp only [noDouble,Schema.NoDouble,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.and_eq_true,evenReturn_iff,and_imp,not_and]
  rfl

theorem noMixed_iff : I.noMixed ↔ I.schema.NoMixed := by
  simp only [noMixed,Schema.NoMixed,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.not_eq_true',Bool.eq_false_iff,Ne,Bool.and_eq_true,Bool.or_eq_true,
    evenReturn_iff,reachable_iff,and_imp,not_and,not_or]
  rfl

/-- Mark the right child precisely when it starts an even return. -/
def mark (x _l r : Fin n) : Bool := I.evenReturn x r

theorem marked_paths (hyp : I.noDouble) {ρ : Schema.Run n}
    (leg : I.schema.Legal ρ) (acc : I.schema.Accept ρ) (d : Word.Ray)
    (v : ∀ i, I.schema.V (ρ (Odd.pref d i))) :
    Eventually (fun i => let a := Odd.pref d i
      d i = I.mark (ρ a) (ρ (a++[false])) (ρ (a++[true]))) := by
  obtain ⟨N,ok⟩ := I.schema.along leg acc d v
  refine ⟨N,fun i hi => ?_⟩
  have e := ok i hi
  dsimp only [mark] at e ⊢
  cases h : d i <;> rw [h] at e
  · have no := I.noDouble_iff.mp hyp _ _ _ (leg _) e
    exact (Bool.eq_false_iff.mpr (fun bad => no ((I.evenReturn_iff ..).mp bad))).symm
  · exact ((I.evenReturn_iff ..).mpr e).symm

/-- Component of the entry state in the variable graph. -/
def same (x y : Fin n) : Bool :=
  I.variableState x && I.variableState y && I.reachable x y && I.reachable y x

/-- Stay in the entry component at all prefixes of an address. -/
def inside (ρ : Schema.Run n) (a : Addr) : Prop :=
  ∀ p w, a = p ++ w → I.same (ρ []) (ρ p)

private theorem trans {x y z : Fin n} (xy : I.schema.Reach x y) (yz : I.schema.Reach y z) :
    I.schema.Reach x z := by
  induction xy with
  | refl => exact yz
  | step e _ ih => exact .step e (ih yz)

/-- Apply at a component entry, taking it as the root of the run. -/
theorem finite_forks (hyp : I.noMixed) {ρ : Schema.Run n}
    (leg : I.schema.Legal ρ) (acc : I.schema.Accept ρ) :
    ∃ k, ∀ a, k ≤ List.length a → ¬Fork (I.inside ρ) a := by
  have atNode {a} (h : I.inside ρ a) :
      (I.schema.V (ρ []) ∧ I.schema.V (ρ a)) ∧ I.schema.Reach (ρ []) (ρ a) ∧
        I.schema.Reach (ρ a) (ρ []) := by
    have mem := h a [] (List.append_nil _).symm
    simp only [same,Bool.and_eq_true,reachable_iff] at mem
    exact ⟨mem.1.1,mem.1.2,mem.2⟩
  apply I.schema.finite_forks (I.noMixed_iff.mp hyp) leg acc
  · intro a w stays p suffix eq
    exact stays p (suffix++w) (by rw [eq,List.append_assoc])
  · exact fun _ h => (atNode h).1.2
  · exact fun _ _ a b => I.trans (atNode a).2.2 (atNode b).2.1

variable {l : Nat} (P : Aut l) (v : P.Q → Bool)

/-- Apply to an already trimmed automaton with supplied variable flags.
Projecting away the letter keeps each ordered pair of successors intact. -/
def ofAut : Input P.states where
  transition x y z := (List.finRange l).any fun a => P.delta a x y z
  variableState := v
  color := P.priority

/-- Both structural theorems apply below any entry in an accepting run,
even when the entry itself is not in an initial state. -/
theorem below {t : InputTree l} {ρ : P.Assignment} (ok : P.Accepting t ρ) (a : Addr) :
    (ofAut P v).schema.Legal (fun w => ρ (a++w)) ∧
    (ofAut P v).schema.Accept (fun w => ρ (a++w)) := by
  constructor
  · intro w
    apply List.any_eq_true.mpr
    exact ⟨t (a++w), List.mem_finRange _, by simpa only [List.append_assoc] using ok.1.2 (a++w)⟩
  intro d
  let β : Word.Branch := ⟨fun i => a ++ Odd.pref d i,d,
    fun i => by rw [Odd.pref_succ,List.append_assoc]⟩
  let r := Word.extend β
  let m := (β.addr 0).length
  have addr (i) : Odd.pref r (m+i) = a ++ Odd.pref d i :=
    congrArg (fun b : Word.Branch => b.addr i) (Word.recover β)
  obtain ⟨e,par,often,N,tail⟩ := ok.2 r
  refine ⟨e,par,?_,N,?_⟩
  · intro k
    obtain ⟨i,hi,hit⟩ := often (m+k)
    refine ⟨i-m,by omega,?_⟩
    dsimp only
    rw [← addr, Nat.add_sub_of_le (show m ≤ i by omega)]
    exact hit
  · intro i hi
    dsimp only
    rw [← addr]
    exact tail _ (by omega)
end Input
end Index.Domain
