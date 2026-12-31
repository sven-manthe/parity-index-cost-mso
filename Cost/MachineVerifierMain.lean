import Cost.MachineRead

/-! Exactness of the deterministic verifier. Every accepted labelling
comes from one legal choice per row, shared across every private play.
Conversely all such choices admit accepted labellings. -/
namespace Cost.Machine.Shape.Instruction
open Row Row.Binary

variable {α : Type} [DecidableEq α] (T : Tree (α × Bool)) (a : Addr → Bool)
  (D : Address → Ink) (r : Addr)

inductive Read : Choice → Prop where
  | length (head : (D (rowAt r)).2 = .length)
      (paid : ∀ i < T.len r, word D r i = .pay ∧ atSlot T a D r i = .via false none) :
      Read .length
  | test (p k : Nat) (y exc : Bool) (head : (D (rowAt r)).2 = .test)
      (lt : p < k) (inside : k < T.len r)
      (ok : (interval T r (incoming T a D r) p exc k).accept y = true)
      (before : ∀ i < p, word D r i = .digit false false)
      (last : word D r p = .digit true exc) (slots : ∀ i ≤ p, atSlot T a D r i = .via y none)
      (turn : word D r k = .turn) (selected : atSlot T a D r k = .via y (some (T.top r p)))
      (other : ∀ i, p < i → i < T.len r → i ≠ k →
        word D r i = .pass ∧ atSlot T a D r i = .via y none) :
      Read (.test p ⟨y,k⟩)

variable {T a D r} {X : Deco} {h : Nat}

theorem extract (ok : Accepts (encode T a) D) (live : Live T r) :
    ∃ c, Read T a D r c := by
  have head := ok (rowAt r)
  have row : encode T a (rowAt r) = .row (a r) := by rw [encode,address_row live,emit]
  rw [row,check,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at head
  have scan := reading ok live
  have begin := state_child (encode T a) D (rowAt r) false
  rw [row,next] at begin
  rcases head with len|test
  · rw [len] at begin
    exact ⟨_,.length len (scan.payment begin)⟩
  · rw [test] at begin
    obtain ⟨p,exc,inside,last,early,via,wait⟩ :=
      scan.before (z := incoming T a D r) (y := (D (rowAt r)).1) begin
    obtain ⟨k,lt,small,yes,turn,sel,rest⟩ := scan.waitUntil inside wait
    exact ⟨_,.test p k _ exc test lt small yes early last via turn sel rest⟩

def Explains (T : Tree (α × Bool)) (a : Addr → Bool) (D : Address → Ink) (X : Deco) :=
  ∀ r, Live T r → Read T a D r (X r)

theorem choices (ok : Accepts (encode T a) D) : ∃ X, Explains T a D X := by
  have pick (r) : ∃ c, Live T r → Read T a D r c := by
    by_cases live : Live T r
    · obtain ⟨c,read⟩ := extract ok live
      exact ⟨c,fun _ => read⟩
    · exact ⟨.length,fun e => False.elim (live e)⟩
  exact Classical.axiomOfChoice pick

namespace Explains
variable (trace : Explains T a D X)
include trace

theorem legal : Legal T X := by
  apply (legal_iff T X).mpr
  intro r live p e test
  have parsed := trace r live
  rw [test] at parsed
  cases parsed with
  | test _ _ _ _ _ lt inside ok =>
    exact ⟨inside,lt,((accept_iff _ _ _ _ _ _ _ lt).mp ok).1⟩

theorem slot (live : Live T r) (inside : h < T.len r) :
    atSlot T a D r h = predict T X (.slot r h) := by
  have parsed := trace r live
  simp only [predict,viaTop]
  generalize X r = c at *
  cases parsed with
  | length _ paid => exact (paid h inside).2
  | test p k y exc head lt _ _ _ _ slots _ sel other =>
    by_cases same : h = k
    · subst h; simpa [guess] using sel
    · simp [same,guess]
      by_cases early : h ≤ p
      · exact slots h early
      · exact (other h (by omega) inside same).2

theorem carried (live : Live T r) : incoming T a D r = previous T X r := by
  cases live with
  | root => rfl
  | @next s e l v ns =>
    have atS : node T (slotAt (rowAt s) e.slot) = .slot s e.slot :=
      cell_slot (cell_at (address_row l) _ (Nat.le_of_lt v.1)) v.1
    have msg := trace.slot l v.1
    unfold incoming
    rw [rowAt_snoc,state_child,encode,address_mark (address_row l) v,emit,next]
    simp [ns]
    rw [markAt,state_child,encode,atS]
    unfold atSlot at msg
    rw [msg,previous_snoc]
    have sent := at_slot T X a s e.slot (!e.yes)
    rw [show child T (.slot s e.slot) (!e.yes) = .mark s e from by
      rw [← atS,← child_eq,via_slot atS v]] at sent
    have same : next (predict T X (.slot s e.slot)) (emit T a (.slot s e.slot))
        (D (slotAt (rowAt s) e.slot)) (!e.yes) = predict T X (.mark s e) := sent
    rw [same]
    rfl

theorem row (live : Live T r) :
    (D (rowAt r)).2 = letter T X (.row r) := by
  have parsed := trace r live
  simp only [letter]
  generalize X r = c at *
  cases parsed with
  | length head | test _ _ _ _ head => exact head

theorem cell (live : Live T r) (inside : h < T.len r) :
    word D r h = letter T X (.cell r h) := by
  have parsed := trace r live
  rw [letter,ite_eq_left inside]
  generalize X r = c at parsed ⊢
  cases parsed with
  | length _ paid => exact (paid h inside).1
  | test p k y exc head lt _ ok early last _ turn _ other =>
    rcases Nat.lt_trichotomy h p with before|same|after
    · simpa [before] using early h before
    · subst h
      rw [trace.carried live] at ok
      have ex := ((accept_iff _ _ _ _ _ _ _ lt).mp ok).2
      have eq := (exc_iff _ _ _ _ _ _ _ lt).mp ex
      simpa [eq] using last
    · by_cases eq : h = k
      · subst h
        simpa [show ¬k < p by omega,show k ≠ p by omega] using turn
      · simpa [show ¬h < p by omega,show h ≠ p by omega,eq] using
          (other h after inside eq).1

end Explains

def Located (u : Address) : Node → Prop
  | .row r => u = rowAt r
  | .cell r h => u = along (rowAt r) h
  | .slot r h => u = slotAt (rowAt r) h
  | .mark r e => u = markAt (rowAt r) e
  | .start => u = []
  | _ => True

omit [DecidableEq α] in
theorem located (T : Tree (α × Bool)) (u : Address) : Located u (node T u) := by
  induction u using snoc_induction with
  | root => rfl
  | child u d ih =>
    rw [child_eq]
    generalize node T u = v at *
    cases v with
    | start => cases d <;> simp [child,Located] at * <;> subst u <;> rfl
    | row r => cases d <;> simp [child,Located,along_zero] at * <;> exact ih
    | cell r h =>
      by_cases inside : h < T.len r <;> cases d <;>
        simp [child,Located,inside,along_succ,slotAt] at * <;> exact ih
    | slot r h =>
      by_cases b : (d && h == 0) = true
      · simp only [child,b,↓reduceIte,Located]
      · simp only [child,ite_eq_right b,Located,markAt,Bool.not_not] at *
        rw [ih]
    | mark r e =>
      cases d <;> by_cases stop : T.stop r e <;>
        simp [child,Located,stop,rowAt_snoc] at * <;> exact ih
    | _ => cases d <;> trivial

theorem sound (T : Tree (α × Bool)) (a : Addr → Bool) (D : Address → Ink)
    (ok : Accepts (encode T a) D) :
    ∃ X, Legal T X ∧ ∀ u, (D u).2 = label T X u := by
  obtain ⟨X,trace⟩ := choices ok
  refine ⟨X,trace.legal,fun u => ?_⟩
  have checked := ok u
  have live := reached T u
  have loc := located T u
  unfold label
  rw [encode] at checked
  generalize node T u = v at *
  cases v with
  | row r => rw [show u = rowAt r from loc]; exact trace.row live
  | cell r h =>
    by_cases inside : h < T.len r
    · rw [show u = along (rowAt r) h from loc]
      exact trace.cell live.1 inside
    · rw [emit,ite_eq_right inside,check,Bool.and_eq_true] at checked
      rw [letter,ite_eq_right inside]
      exact beq_iff_eq.mp checked.2
  | slot r h =>
    have st := trace.slot live.1 live.2
    unfold atSlot at st
    rw [show u = slotAt (rowAt r) h from loc] at checked ⊢
    rw [st,predict,emit,check,beq_iff_eq] at checked
    cases t : X r <;> simpa [letter,guess,t] using checked
  | _ => simpa [check,emit,letter] using checked

end Cost.Machine.Shape.Instruction
