import Cost.Digits
import Cost.Table

/-! The two possible infinite tails and their realization in a winning
plan. Each assumption on the finite rounds is explicit. -/
namespace Cost
open Index.Round

private theorem stable {f : Nat → Nat} {n b : Nat}
    (cap : ∀ i ≥ n, f i ≤ b) (grow : ∀ i ≥ n, f i ≤ f (i+1)) :
    ∃ m ≥ n, ∀ i ≥ m, f (i+1) = f i := by
  obtain ⟨k,⟨m,hm,eq⟩,le⟩ := greatest_nat
    (p := fun k => ∃ j ≥ n, f j = k) ⟨_,n,Nat.le_refl _,rfl⟩ (b := b)
    (by rintro _ ⟨j,hj,rfl⟩; exact cap j hj)
  have tail (i) (hi : m ≤ i) : f i = k := by
    induction hi with
    | refl => exact eq
    | @step i hi ih =>
      exact Nat.le_antisymm (le _ ⟨i+1, Nat.le.step (Nat.le_trans hm hi),rfl⟩)
        (Nat.le_trans (Nat.le_of_eq ih.symm) (grow i (Nat.le_trans hm hi)))
  exact ⟨m,hm,fun i hi => (tail _ (by omega)).trans (tail i hi).symm⟩

namespace Digits

theorem tails {n : Nat} {x : Nat → Charges} {h : Nat → Nat} {kind : Nat → Kind}
    (fit : ∀ i, h i + 1 < n) (cap : ∀ i j, j < n → (x i).a j < n)
    (rounds : ∀ i, Round (x i) (x (i+1)) (h i) (kind i)) :
    ∃ j, j+1 < n ∧
      (Eventually (fun i => h i = j ∧ kind i = .main) ∨
       (Eventually (fun i => j < h i ∨ (h i = j ∧ kind i = .no)) ∧
        Often (fun i => h i = j ∧ kind i = .no))) := by
  obtain ⟨j,⟨m,ge⟩,maximal⟩ := greatest_nat
    (p := fun j => Eventually (fun i => j ≤ h i))
    ⟨0,0,fun _ _ => Nat.zero_le _⟩ (b := n) (by
      rintro _ ⟨m,ge⟩
      have := ge m (Nat.le_refl _)
      have := fit m
      omega)
  have room : j+1 < n := by
    have := ge m (Nat.le_refl _)
    have := fit m
    omega
  have freq : Often (fun i => h i = j) := by
    intro k
    apply Classical.byContradiction
    intro none
    have le := maximal (j+1) ⟨max m k,by
      intro i hi
      have ne : h i ≠ j := fun eq => none ⟨i,by omega,eq⟩
      have := ge i (by omega)
      omega⟩
    omega
  obtain ⟨a,ma,flat⟩ := stable (f := fun i => (x i).d j) (n := m) (b := 2*n)
    (fun i _ => by have := cap i j (by omega); unfold Charges.d; omega)
    (fun i hi => ((rounds i).facts j (ge i hi)).1)
  have fixed (i) (hi : a ≤ i) : (x (i+1)).d j = (x a).d j := by
    induction hi with
    | refl => exact flat _ (Nat.le_refl _)
    | @step i hi ih => exact (flat (i+1) (Nat.le.step hi)).trans ih
  have test (i) (hi : a ≤ i) :
      (x a).d j % 2 = 1 ↔ j = h i ∧ kind i = .main := by
    rw [← fixed i hi]
    exact ((rounds i).facts j (ge i (by omega))).2.1
  refine ⟨j,room,?_⟩
  by_cases odd : (x a).d j % 2 = 1
  · left
    exact ⟨a,fun i hi => ⟨((test i hi).mp odd).1.symm,((test i hi).mp odd).2⟩⟩
  right
  have no (i) (hi : a ≤ i) (eq : h i = j) : kind i = .no := by
    cases e : kind i with
    | no => rfl
    | main => exact False.elim (odd ((test i hi).mpr ⟨eq.symm,e⟩))
    | yes =>
      have gain := ((rounds i).facts j (by omega)).2.2 eq.symm e
      exact False.elim (Nat.ne_of_lt gain (flat i hi).symm)
  constructor
  · refine ⟨a,fun i hi => ?_⟩
    by_cases eq : h i = j
    · exact .inr ⟨eq,no i hi eq⟩
    · have := ge i (by omega)
      exact .inl (by omega)
  · intro k
    obtain ⟨i,hi,eq⟩ := freq (max a k)
    exact ⟨i,by omega,eq,no i (by omega) eq⟩

end Digits

/-- At each marked round both target names have the same actual parent.
Choose the ancestor of the next marked round, with no limit argument. -/
theorem parents {mark : Nat → Prop} (parent : Nat → Bool → Bool)
    (often : Often mark) (common : ∀ i, mark i → ∀ u v, parent i u = parent i v) :
    ∃ name : Nat → Bool, ∀ i, parent i (name (i+1)) = name i := by
  have existsMark (i) : ∃ k, mark (i+k) := by
    obtain ⟨j,ge,m⟩ := often i
    exact ⟨j-i,by rwa [show i+(j-i)=j by omega]⟩
  let gap i := (least_nat (existsMark i)).choose
  have hit i : mark (i+gap i) := (least_nat (existsMark i)).choose_spec.1
  have first i k : mark (i+k) → gap i ≤ k := (least_nat (existsMark i)).choose_spec.2 k
  let ancestor (i k : Nat) := Nat.rec (motive := fun _ => Nat → Bool)
    (fun j => parent j false) (fun _ f j => parent j (f (j+1))) k i
  refine ⟨fun i => ancestor i (gap i),?_⟩
  intro i
  change parent i (ancestor (i+1) (gap (i+1))) = ancestor i (gap i)
  have hi := hit i
  cases e : gap i with
  | zero =>
    rw [e,Nat.add_zero] at hi
    exact common i hi _ false
  | succ k =>
    have le := first i (gap (i+1)+1) (by
      rw [show i+(gap (i+1)+1) = i+1+gap (i+1) by omega]
      exact hit _)
    have ge := first (i+1) k (by rwa [show i+1+k = i+gap i by omega])
    rw [show gap (i+1) = k by omega]


namespace Game
variable {G : Game} {t : G.Tree} {b : Nat}

abbrev Plan (t : G.Tree) (b : Nat) := (board t b).Plan (exits t b)

/-- A finite nonempty portion of an actual strategy play. The mark
requires a reset target, possibly the very last state of the piece. -/
def Piece (P : Plan t b) (x y : P.S) (mark : Prop) :=
  ∃ (len : Nat) (s : Nat → P.S) (d : Nat → G.Reply),
    0 < len ∧ s 0 = x ∧ s len = y ∧
    (∀ i < len, ¬ (exits t b).stop (P.pos (s i)) (P.play (s i)) (d i) ∧
      s (i+1) = P.update (s i) (d i)) ∧
    (mark → ∃ j, 0 < j ∧ j ≤ len ∧ (P.pos (s j)).2 % 2 = 1)

/-- Join physical edges at round boundaries. There is no assumption
of a uniform bound on the number of edges per round. -/
theorem no_chain (P : Plan t b) {mark : Nat → Prop} (often : Often mark)
    (x : Nat → P.S) (pieces : ∀ i, Piece P (x i) (x (i+1)) (mark i)) : False := by
  obtain ⟨len,hs⟩ := Classical.axiomOfChoice pieces
  obtain ⟨s,hd⟩ := Classical.axiomOfChoice hs
  obtain ⟨d,h⟩ := Classical.axiomOfChoice hd
  let c : Nat → Nat := Nat.rec 0 (fun i a => a + len i)
  have succ (i) : c (i+1) = c i + len i := rfl
  have grow (i) : c i < c (i+1) := by
    have := (h i).1
    rw [succ]
    omega
  have mono {i j} (le : i ≤ j) : c i ≤ c j := by
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grow _))
  have large (i) : i ≤ c i := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (grow i)
  have cover (j) : ∃ i, c i ≤ j ∧ j < c (i+1) := by
    obtain ⟨i,hi,last⟩ := greatest_nat (p := fun i => c i ≤ j)
      ⟨0,Nat.zero_le j⟩ (b := j) (fun k hk => Nat.le_trans (large k) hk)
    exact ⟨i,hi,Nat.lt_of_not_ge (fun bad => Nat.not_succ_le_self i (last _ bad))⟩
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice cover
  let v (j) := s (k j) (j - c (k j))
  let r (j) := d (k j) (j - c (k j))
  have atV (i j) (lo : c i ≤ j) (hi : j < c (i+1)) : v j = s i (j-c i) := by
    obtain ⟨a,z⟩ := hk j
    have eq : k j = i := by
      by_cases lt : k j < i
      · have := mono (show k j + 1 ≤ i from lt)
        omega
      by_cases gt : i < k j
      · have := mono (show i + 1 ≤ k j from gt)
        omega
      omega
    simp [v,eq]
  have atEnd (i j) (lo : c i ≤ j) (hi : j ≤ c (i+1)) : v j = s i (j-c i) := by
    by_cases lt : j < c (i+1)
    · exact atV _ _ lo lt
    have eq : j = c (i+1) := by omega
    subst j
    rw [atV (i+1) _ (Nat.le_refl _) (grow (i+1)),Nat.sub_self,(h (i+1)).2.1,
      succ, Nat.add_sub_cancel_left,(h i).2.2.1]
  have follows (j) :
      ¬ (exits t b).stop (P.pos (v j)) (P.play (v j)) (r j) ∧
      v (j+1) = P.update (v j) (r j) := by
    obtain ⟨lo,hi⟩ := hk j
    rw [atEnd (k j) (j+1) (by omega) hi,
      show j+1-c (k j) = j-c (k j)+1 by omega]
    rw [succ] at hi
    exact (h (k j)).2.2.2.1 _ (by omega)
  obtain ⟨e,even,freq,n,bd⟩ := P.inf v r (fun i => (follows i).1) (fun i => (follows i).2) false
  obtain ⟨a,_,he⟩ := freq 0
  change (P.pos (v a)).2 % 2 = e at he
  obtain ⟨i,ni,m⟩ := often n
  obtain ⟨j,pos,le,bad⟩ := (h i).2.2.2.2 m
  have big := large i
  have ok := bd (c i+j) (by omega)
  change (P.pos (v (c i+j))).2 % 2 ≤ e at ok
  rw [atEnd i _ (by omega) (by rw [succ]; omega),Nat.add_sub_cancel_left] at ok
  omega

/-- At the recurrent No exits use the same parent for both targets.
At all other rounds it suffices to retain the actual parent of each
successor separately. -/
theorem no_fork_chain (P : Plan t b) {mark : Nat → Prop} (often : Often mark)
    (x : Nat → Bool → P.S) (parent : Nat → Bool → Bool)
    (common : ∀ i, mark i → ∀ u v, parent i u = parent i v)
    (pieces : ∀ i u, Piece P (x i (parent i u)) (x (i+1) u) (mark i)) : False := by
  obtain ⟨name,links⟩ := parents parent often common
  apply no_chain P often (fun i => x i (name i))
  intro i
  have piece := pieces i (name (i+1))
  rw [links] at piece
  exact piece


open Digits

/-- Sufficient local conditions for the cyclic lower bound. States are
the actual histories retained in the plan at the start of each round.
The name false is a, true is c. A main round of mode j+2 has h=j,
N_(j+1) and Y_(j+1) also have h=j. -/
structure Rounds (n : Nat) (P : Plan t (n-1)) where
  state : Nat → Nat → Bool → P.S
  h : Nat → Nat
  kind : Nat → Kind
  record : Nat → Word
  fit : ∀ i, h i + 1 < n
  bounded : ∀ i j, j < n → record i j < n
  charges : ∀ i, Round
    ⟨fun j => (P.pos (state i j false)).2 / 2,fun j => (P.pos (state i j true)).2 / 2⟩
    ⟨fun j => (P.pos (state (i+1) j false)).2 / 2,
     fun j => (P.pos (state (i+1) j true)).2 / 2⟩ (h i) (kind i)
  /-- Main marks have effective index at least the mode. -/
  progress : ∀ i j, h i = j → kind i = .main → record i (j+1) ≤ record (i+1) (j+1)
  /-- Matching columns on consecutive equal main modes and no increase
  at the mode exclude both reasons for an exceptional last digit. -/
  ordinary : ∀ i j, h i = j → kind i = .main → h (i+1) = j → kind (i+1) = .main →
    record (i+2) (j+1) = record (i+1) (j+1) →
    Piece P (state (i+1) (j+1) true) (state (i+2) (j+1) true) True
  /-- At No the two targets extend the very same resetting history. -/
  ancestry : ∀ i j, j+1 < n → (j < h i ∨ (h i = j ∧ kind i = .no)) →
    ∃ parent : Bool → Bool,
      ((h i = j ∧ kind i = .no) → ∀ u v, parent u = parent v) ∧
      ∀ u, Piece P (state i (j+1) (parent u)) (state (i+1) (j+1) u)
        (h i = j ∧ kind i = .no)

theorem no_rounds {n : Nat} {P : Plan t (n-1)} (R : Rounds n P) : False := by
  let x (i) : Charges := ⟨fun j => (P.pos (R.state i j false)).2 / 2,
    fun j => (P.pos (R.state i j true)).2 / 2⟩
  have cap (i j) (_ : j < n) : (x i).a j < n := by
    have le : (x i).a j ≤ n-1 := (P.legal (R.state i j false)).1
    omega
  obtain ⟨j,room,tail⟩ := tails R.fit cap R.charges
  rcases tail with ⟨m,main⟩ | ⟨⟨m,side⟩,often⟩
  · obtain ⟨a,ma,flat⟩ := stable (f := fun i => R.record i (j+1)) (n := m) (b := n)
      (fun i _ => Nat.le_of_lt (R.bounded i _ room))
      (fun i hi => R.progress i j (main i hi).1 (main i hi).2)
    apply no_chain P (mark := fun _ => True) (fun i => ⟨i,Nat.le_refl _,trivial⟩)
      (fun i => R.state (a+i+1) (j+1) true)
    intro i
    obtain ⟨e,k⟩ := main (a+i) (by omega)
    obtain ⟨e',k'⟩ := main (a+i+1) (by omega)
    exact R.ordinary _ _ e k e' k' (flat (a+i+1) (by omega))
  · let mark i := R.h (m+i) = j ∧ R.kind (m+i) = .no
    have frequ : Often mark := by
      intro i
      obtain ⟨a,ge,hit⟩ := often (m+i)
      refine ⟨a-m,by omega,?_⟩
      unfold mark
      rwa [show m+(a-m)=a by omega]
    obtain ⟨par,ok⟩ := Classical.axiomOfChoice (fun i =>
      R.ancestry (m+i) j room (side _ (Nat.le_add_right m i)))
    exact no_fork_chain P frequ (fun i => R.state (m+i) (j+1)) par
      (fun i => (ok i).1) (fun i => (ok i).2)

end Game
end Cost
