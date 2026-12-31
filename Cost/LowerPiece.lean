import Cost.Tail

namespace Cost.Row
open Index.Round

/-- A nonempty piece of an actual history, with a reset when required. -/
def Piece {S : Type} (L : S → Op → S → Prop) (x y : S) (mark : Prop) :=
  ∃ (len : Nat) (s : Nat → S) (o : Nat → Op),
    0 < len ∧ s 0 = x ∧ s len = y ∧
    (∀ i < len, L (s i) (o i) (s (i+1))) ∧
    (mark → ∃ j < len, o j = .reset)

variable {S : Type} {L : S → Op → S → Prop}
variable {x y z : S} {m q : Prop}

theorem Piece.single {o : Op} (step : L x o y) (mark : m → o = .reset) :
    Piece L x y m := by
  refine ⟨1, fun i => if i = 0 then x else y, fun _ => o, by decide, by simp, by simp,
    ?_, fun h => ⟨0, by decide, mark h⟩⟩
  intro i hi
  have eq : i = 0 := by omega
  simpa [eq] using step

/-- Forget or weaken the reset requirement on a finite piece. -/
theorem Piece.weaken (p : Piece L x y m) (imp : q → m) : Piece L x y q := by
  obtain ⟨len, s, r, pos, start, stop, follows, mark⟩ := p
  exact ⟨len, s, r, pos, start, stop, follows, fun h => mark (imp h)⟩

/-- Concatenation through the same actual strategy state, preserving any
reset occurring in either part. -/
theorem Piece.append (p : Piece L x y m) (p' : Piece L y z q) :
    Piece L x z (m ∨ q) := by
  classical
  obtain ⟨a, s, r, ap, xs, ys, step, mark⟩ := p
  obtain ⟨c, u, v, cp, yu, zu, step', mark'⟩ := p'
  let f i := if i < a then s i else u (i-a)
  let d i := if i < a then r i else v (i-a)
  have boundary : f a = s a := by simp [f,yu,ys]
  refine ⟨a+c, f, d, by omega, by simpa [f,ap] using xs,
    by simpa [f,show ¬ a+c < a by omega] using zu, ?_, ?_⟩
  · intro i hi
    by_cases h : i < a
    · have eq : f (i+1) = s (i+1) := by
        by_cases k : i+1 < a
        · simp [f,k]
        · rw [show i+1 = a by omega, boundary]
      simpa [f,d,h,eq] using step i h
    · have k : ¬ i+1 < a := by omega
      have eq : i+1-a = i-a+1 := by omega
      simpa [f,d,h,k,eq] using step' (i-a) (by omega)
  · rintro (h | h)
    · obtain ⟨i,hi,flag⟩ := mark h
      exact ⟨i,by omega,by simpa [d,hi] using flag⟩
    · obtain ⟨i,hi,flag⟩ := mark' h
      exact ⟨a+i,by omega,by simpa [d,show ¬ a+i < a by omega] using flag⟩

/-- Concatenation with a supplied reset implication. -/
theorem Piece.join (p : Piece L x y m) (p' : Piece L y z q) (imp : k → m ∨ q) :
    Piece L x z k := (p.append p').weaken imp

end Cost.Row

namespace Cost.Row

variable {S : Type} {L : S → Op → S → Prop}

/-- Select respective self-skips unless the payment raises the charge
of the later name. The chosen states have the supplied common target
property, and each extension remembers its own actual parent. -/
theorem choose_ordered_pair {Q : Bool → S → Prop}
    (charge : S → Nat) (x : Bool → S) (first : Bool)
    (skip : ∀ u, ∃ y, Q u y ∧ charge y = charge (x u) ∧ Piece L (x u) y False)
    (pay : ∃ y, Q (!first) y ∧ charge y = charge (x first) + 1 ∧
      Piece L (x first) y False) :
    ∃ (y : Bool → S) (parent : Bool → Bool),
      (∀ u, Q u (y u) ∧ charge (x u) ≤ charge (y u) ∧
        Piece L (x (parent u)) (y u) False) ∧
      charge (y first) < charge (y (!first)) := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice skip
  obtain ⟨z, qz, ch, piece⟩ := pay
  by_cases already : charge (x first) < charge (x (!first))
  · exact ⟨s, id, fun u => ⟨(hs u).1, by simp [(hs u).2.1], (hs u).2.2⟩,
      by simpa only [(hs first).2.1, (hs (!first)).2.1] using already⟩
  let y u := if u = first then s u else z
  refine ⟨y, fun _ => first, ?_, ?_⟩
  · intro u
    by_cases eq : u = first
    · subst u
      simpa [y, (hs first).2.1] using And.intro (hs first).1 (hs first).2.2
    · have eq' : u = !first := by cases u <;> cases first <;> simp_all
      subst u
      have ne : (!first) ≠ first := by cases first <;> decide
      simpa [y,ne,ch,Nat.le_succ_of_le (Nat.le_of_not_gt already)] using
        And.intro qz piece
  · have ne : (!first) ≠ first := by cases first <;> decide
    simp [y, ne, ch, (hs first).2.1]

end Cost.Row

namespace Cost.Row

variable {S : Type} {L : S → Op → S → Prop}

/-- Before the first digit the retained histories are the entry histories.
Subsequent digit steps have a nonempty prefix from an actual ancestor. -/
def Prefix (L : S → Op → S → Prop) (x y : S) := x = y ∨ Piece L x y False

theorem Prefix.extend {x y z : S} {mark : Prop}
    (pre : Prefix L x y) (step : Piece L y z mark) : Piece L x z mark := by
  rcases pre with rfl | pre
  · exact step
  · exact pre.join step Or.inr

theorem Prefix.step {x y z : S} (pre : Prefix L x y)
    (step : Piece L y z False) : Prefix L x z := .inr (pre.extend step)

abbrev Histories (S : Type) := Nat → Bool → S

def Histories.charges (x : Histories S) (charge : S → Nat) : Digits.Charges :=
  ⟨fun j => charge (x j false), fun j => charge (x j true)⟩

end Cost.Row
