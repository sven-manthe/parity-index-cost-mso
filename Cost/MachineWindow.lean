import Cost.MachineVerifier

/-! Interpretation of the finite registers. -/
namespace Cost.Machine.Shape.Instruction
open Row Row.Binary

variable {α : Type} (T : Tree (α × Bool)) (X : Deco)

def send (r : Addr) (e : Mark) : Option (Track α) :=
  match X r with
  | .length => none
  | .test p f => if e = f then some (T.top r p) else none

def previous (r : Addr) : Option (Track α) :=
  match r.reverse with
  | [] => none
  | e :: l => send T X l.reverse e

theorem previous_snoc (r : Addr) (e : Mark) :
    previous T X (r ++ [e]) = send T X r e := by simp [previous]

variable [DecidableEq α]

theorem differs_iff (r : Addr) (p : Nat) :
    differs (previous T X r) (T.bot r p) = true ↔ Mismatch T X r p := by
  induction r using snoc_induction with
  | root => simp [Mismatch,previous,differs]
  | child s e _ =>
    rw [previous_snoc]
    unfold Mismatch
    have pair (u : Addr) (v : Mark) : s ++ [e] = u ++ [v] ↔ s = u ∧ e = v := by
      constructor
      · intro same
        have both := List.append_inj same (by simpa using congrArg List.length same)
        exact ⟨both.1,by simpa using both.2⟩
      · rintro ⟨rfl,rfl⟩; rfl
    simp only [pair]
    have strip (A : Addr → Nat → Mark → Prop) :
        (∃ u i v, (s = u ∧ e = v) ∧ A u i v) ↔ ∃ i, A s i e := by
      constructor
      · rintro ⟨u,i,v,⟨rfl,rfl⟩,ok⟩; exact ⟨i,ok⟩
      · rintro ⟨i,ok⟩; exact ⟨s,i,e,⟨rfl,rfl⟩,ok⟩
    rw [strip]
    cases h : X s with
    | length => simp [send,h,differs]
    | test q f =>
      by_cases eq : e = f
      · simp [send,h,differs,eq]
      · simp [send,h,differs,eq,Ne.symm eq]

open Classical in
noncomputable def interval (r : Addr) (z : Option (Track α)) (p : Nat) (exc : Bool)
    (h : Nat) : Window :=
  ⟨exc,differs z (T.bot r p),!T.flag r p,decide (p+2 ≤ h),
    decide (HasBlank T r (p+1) h)⟩

variable (r : Addr) (p h : Nat) (z : Option (Track α)) (exc : Bool)

theorem initial :
    interval T r z p exc (p+1) =
      ⟨exc,differs z (T.bot r p),!T.flag r p,false,false⟩ := by
  have none : ¬ HasBlank T r (p+1) (p+1) := by rintro ⟨_,_,_,_⟩; omega
  simp [interval,none]

theorem more (lt : p < h) :
    interval T r z p exc (h+1) = (interval T r z p exc h).more (T.flag r h) := by
  have eq : HasBlank T r (p+1) (h+1) ↔ HasBlank T r (p+1) h ∨ T.flag r h = false := by
    constructor
    · rintro ⟨i,lo,hi,f⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
      · exact .inl ⟨i,lo,l,f⟩
      · exact .inr f
    · rintro (⟨i,lo,hi,f⟩|f)
      · exact ⟨i,lo,by omega,f⟩
      · exact ⟨h,lt,by omega,f⟩
  simp [interval,Window.more,show p+2 ≤ h+1 by omega]
  rw [Bool.eq_iff_iff]; simp [eq]

omit [DecidableEq α] in
theorem blank (lt : p < h) :
    HasBlank T r p h ↔ T.flag r p = false ∨ HasBlank T r (p+1) h := by
  constructor
  · rintro ⟨i,lo,hi,f⟩
    rcases Nat.eq_or_lt_of_le lo with eq|l
    · exact .inl (eq ▸ f)
    · exact .inr ⟨i,l,hi,f⟩
  · rintro (f|⟨i,lo,hi,f⟩)
    · exact ⟨p,by omega,lt,f⟩
    · exact ⟨i,by omega,hi,f⟩

omit [DecidableEq α] in
theorem here :
    JustHere T r p h ↔ T.flag r p = false ∧ ¬ HasBlank T r (p+1) h := by
  apply and_congr_right
  intro _
  constructor
  · rintro yes ⟨i,l,u,f⟩
    rw [yes i l u] at f
    contradiction
  · intro no i l u
    cases e : T.flag r i with
    | true => rfl
    | false => exact False.elim (no ⟨i,l,u,e⟩)

theorem accept_iff (y : Bool) (lt : p < h) :
    (interval T r z p exc h).accept y = true ↔
      (if y then HasBlank T r p h else p+2 ≤ h) ∧
      (exc = true ↔ differs z (T.bot r p) = true ∨ (y = true ∧ JustHere T r p h)) := by
  rw [here,blank T r p h lt]
  cases y <;> simp [interval,Window.accept]
  intro _; rw [Bool.eq_iff_iff]; simp

open Classical in
theorem exc_iff (y : Bool) (lt : p < h) :
    (exc = true ↔ differs (previous T X r) (T.bot r p) = true ∨
      (y = true ∧ JustHere T r p h)) ↔ exc = decide (Exc T X r p ⟨y,h⟩) := by
  rw [differs_iff,Bool.eq_iff_iff (a := exc) (b := decide _),decide_eq_true_eq,Exc]
  cases y <;> simp [yes_equal T r p h lt]

end Cost.Machine.Shape.Instruction
