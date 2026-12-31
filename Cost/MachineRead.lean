import Cost.MachineDraw

/-! Reading back the two distinguished positions in a tested row.
A before or waiting state cannot accept an end marker. Thus on a
finite row both positions exist without any fairness assumption. -/
namespace Cost.Machine.Shape.Instruction
open Row Row.Binary

variable {α : Type} [DecidableEq α] (T : Tree (α × Bool)) (a : Addr → Bool)
  (D : Address → Ink) (r : Addr)

noncomputable abbrev atCell (h : Nat) := state (encode T a) D (along (rowAt r) h)
noncomputable abbrev incoming := (state (encode T a) D (rowAt r)).prev
noncomputable abbrev atSlot (h : Nat) := state (encode T a) D (slotAt (rowAt r) h)
abbrev word (h : Nat) := (D (along (rowAt r) h)).2

structure Scan : Prop where
  endOk : endState (atCell T a D r (T.len r)) = true
  cells : ∀ h < T.len r, checkCell (atCell T a D r h) (word D r h) = true
  left : ∀ h < T.len r, atCell T a D r (h+1) =
    main (T.flag r h) (T.bot r h,T.top r h) (atCell T a D r h) (word D r h)
  right : ∀ h < T.len r, atSlot T a D r h = side (atCell T a D r h) (word D r h)

variable {T a D r} {h p : Nat} {y exc : Bool} {z : Option (Track α)}

theorem reading (ok : Accepts (encode T a) D) (live : Live T r) :
    Scan T a D r := by
  constructor
  · have last := ok (along (rowAt r) (T.len r))
    rw [encode,cell_at (address_row live) _ (Nat.le_refl _),emit,ite_eq_right (Nat.lt_irrefl _),
      check,Bool.and_eq_true] at last
    exact last.1
  · intro j lt
    have := ok (along (rowAt r) j)
    rw [encode,cell_at (address_row live) j (Nat.le_of_lt lt),emit,ite_eq_left lt,check] at this
    exact this
  · intro j lt
    unfold atCell
    rw [along_succ,state_child,encode,cell_at (address_row live) j (Nat.le_of_lt lt),emit,
      ite_eq_left lt]
    rfl
  · intro j lt
    unfold atSlot slotAt
    rw [state_child,encode,cell_at (address_row live) j (Nat.le_of_lt lt),emit,ite_eq_left lt]
    rfl

theorem backward {N : Nat} {motive : ∀ i, i ≤ N → Prop}
    (self : motive N (Nat.le_refl _))
    (of_succ : ∀ i, (hi : i < N) → motive (i+1) hi → motive i (Nat.le_of_lt hi))
    (i : Nat) (hi : i ≤ N) : motive i hi := by
  generalize eq : N-i = k
  induction k generalizing i with
  | zero =>
    have : i = N := by omega
    subst i
    exact self
  | succ k ih => exact of_succ i (by omega) (ih (i+1) (by omega) (by omega))

namespace Scan
variable (s : Scan T a D r)
include s

theorem payment (start : atCell T a D r 0 = .payment) :
    ∀ h < T.len r, word D r h = .pay ∧ atSlot T a D r h = .via false none := by
  have eq (h : Nat) (lt : h < T.len r) : atCell T a D r h = .payment := by
    induction h with
    | zero => exact start
    | succ h ih =>
      rw [s.left h (by omega),ih (by omega)]
      cases word D r h <;> rfl
  intro h lt
  have good := s.cells h lt
  rw [eq h lt] at good
  rw [s.right h lt,eq h lt]
  cases w : word D r h <;> rw [w] at good <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem tail (start : atCell T a D r h = .tail y) :
    ∀ i, h ≤ i → i < T.len r → word D r i = .pass ∧ atSlot T a D r i = .via y none := by
  have eq (i : Nat) (hi : h ≤ i) (lt : i < T.len r) : atCell T a D r i = .tail y := by
    induction i with
    | zero => exact (Nat.eq_zero_of_le_zero hi) ▸ start
    | succ i ih =>
      by_cases last : h = i+1
      · exact last ▸ start
      rw [s.left i (by omega),ih (by omega) (by omega)]
      cases word D r i <;> rfl
  intro i hi lt
  have good := s.cells i lt
  rw [eq i hi lt] at good
  rw [s.right i lt,eq i hi lt]
  cases w : word D r i <;> rw [w] at good <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem before (start : atCell T a D r 0 = .before y z) :
    ∃ p exc, p < T.len r ∧ word D r p = .digit true exc ∧
      (∀ i < p, word D r i = .digit false false) ∧
      (∀ i ≤ p, atSlot T a D r i = .via y none) ∧
      atCell T a D r (p+1) = .waiting y (T.top r p) (interval T r z p exc (p+1)) := by
  have search (i : Nat) (hi : i ≤ T.len r) (q : atCell T a D r i = .before y z)
      (seen : ∀ j < i, word D r j = .digit false false ∧ atSlot T a D r j = .via y none) :
      ∃ p exc, p < T.len r ∧ word D r p = .digit true exc ∧
        (∀ j < p, word D r j = .digit false false) ∧
        (∀ j ≤ p, atSlot T a D r j = .via y none) ∧
        atCell T a D r (p+1) = .waiting y (T.top r p) (interval T r z p exc (p+1)) := by
    induction i, hi using backward with
    | self =>
      have bad := s.endOk
      rw [q] at bad
      contradiction
    | of_succ i hi ih =>
      have good := s.cells i hi
      rw [q] at good
      have slot : atSlot T a D r i = .via y none := by rw [s.right i hi,q]; rfl
      have split : word D r i = .digit false false ∨ ∃ b, word D r i = .digit true b := by
        cases w : word D r i <;> rw [w] at good <;> try contradiction
        rename_i l e
        cases l <;> cases e <;> simp_all [checkCell]
      rcases split with more|⟨b,last⟩
      · apply ih
        · rw [s.left i hi,q,more]; rfl
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
          · exact seen j lt
          · exact ⟨more,slot⟩
      · refine ⟨i,b,hi,last,fun j hj => (seen j hj).1,?_,?_⟩
        · intro j hj
          rcases Nat.lt_or_eq_of_le hj with lt|rfl
          · exact (seen j lt).2
          · exact slot
        · rw [s.left i hi,q,last,initial]; rfl
  exact search 0 (Nat.zero_le _) start (by simp)

theorem waitUntil (lt : p < T.len r)
    (start : atCell T a D r (p+1) = .waiting y (T.top r p) (interval T r z p exc (p+1))) :
    ∃ k, p < k ∧ k < T.len r ∧ (interval T r z p exc k).accept y = true ∧
      word D r k = .turn ∧ atSlot T a D r k = .via y (some (T.top r p)) ∧
      ∀ i, p < i → i < T.len r → i ≠ k →
        word D r i = .pass ∧ atSlot T a D r i = .via y none := by
  have search (i : Nat) (hi : i ≤ T.len r) (pi : p < i)
      (q : atCell T a D r i = .waiting y (T.top r p) (interval T r z p exc i))
      (seen : ∀ j, p < j → j < i → word D r j = .pass ∧ atSlot T a D r j = .via y none) :
      ∃ k, p < k ∧ k < T.len r ∧ (interval T r z p exc k).accept y = true ∧
        word D r k = .turn ∧ atSlot T a D r k = .via y (some (T.top r p)) ∧
        ∀ j, p < j → j < T.len r → j ≠ k →
          word D r j = .pass ∧ atSlot T a D r j = .via y none := by
    induction i, hi using backward with
    | self =>
      have bad := s.endOk
      rw [q] at bad
      contradiction
    | of_succ i hi ih =>
      have good := s.cells i hi
      rw [q] at good
      have split : word D r i = .pass ∨ word D r i = .turn := by
        cases w : word D r i <;> rw [w] at good <;> try contradiction
        all_goals simp
      rcases split with skip|turn
      · apply ih (by omega)
        · rw [s.left i hi,q,skip,more _ _ _ _ _ _ pi]; rfl
        · intro j pj hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with smaller|rfl
          · exact seen j pj smaller
          · refine ⟨skip,?_⟩
            rw [s.right _ hi,q,skip]; rfl
      · rw [turn] at good
        refine ⟨i,pi,hi,good,turn,?_,?_⟩
        · rw [s.right i hi,q,turn]; rfl
        · intro j pj hj diff
          by_cases earlier : j < i
          · exact seen j pj earlier
          · apply s.tail (h := i+1) _ j (by omega) hj
            rw [s.left i hi,q,turn]; rfl
  exact search (p+1) lt (by omega) start (by intros; omega)

end Scan

end Cost.Machine.Shape.Instruction
