import Index.Guide.Spec
import Index.Guide.ObserverSpec
import Index.Sharp.Control

/-! The word machine follows one legal Y transition per input letter,
taking the direction selected by the row for that transition. -/
namespace Index.Guide
open Factor

variable {l : Nat}

/-- Every proposed response tree has a losing path if Y accepts. -/
theorem bad_of_accepts (Y : Aut l) (t : InputTree l) (f : Addr → Row Y)
    (hy : Y.accepts t) : Bad Y t f := by
  obtain ⟨β, ⟨h0, hnext⟩, hpar⟩ := hy
  let out (u : Addr) := f u (β u) (β (u++[false])) (β (u++[true]))
  let branch : Nat → Addr := Nat.rec [] (fun _ u => u ++ [out u])
  let δ : Word.Ray := fun i => out (branch i)
  have path (i : Nat) : Odd.pref δ i = branch i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Odd.pref_succ, ih]
  refine ⟨δ, fun i => β (Odd.pref δ i), h0, ?_, hpar δ⟩
  intro i
  refine ⟨_, _, hnext (Odd.pref δ i), ?_, ?_⟩
  · change out (Odd.pref δ i) = out (branch i)
    rw [path]
  · simp only [Odd.pref_succ]
    cases δ i <;> rfl

namespace Response
variable (Y : Aut l)

def rows : Listing (Row Y) :=
  .arr _ (.arr _ (.arr _ .bool))

def rowEq : DecidableEq (Row Y) := by
  letI : DecidableEq (Y.Q → Bool) := Listing.decFunc (.fin _)
  letI : DecidableEq (Y.Q → Y.Q → Bool) := Listing.decFunc (.fin _)
  exact Listing.decFunc (.fin _)

abbrev Letter := Fin l × Row Y × Bool
def letters : Listing (Letter Y) := .prod (.fin _) (.prod (rows Y) .bool)

def encode (a : Fin l) (f : Row Y) (d : Bool) : (letters Y).Id :=
  letI := rowEq Y
  (letters Y).code (a, f, d)

theorem read_encode (a : Fin l) (f : Row Y) (d : Bool) :
    (letters Y).read (encode Y a f d) = (a, f, d) := by
  letI := rowEq Y
  exact Listing.read_code _ _

def legal (q : Y.Q) (w : Letter Y) (r : Y.Q) : Bool :=
  (List.finRange Y.states).any fun a =>
    (List.finRange Y.states).any fun b =>
      Y.delta w.1 q a b && decide (w.2.1 q a b = w.2.2) &&
        decide ((if w.2.2 then b else a) = r)

theorem legal_iff (q : Y.Q) (w : Letter Y) (r : Y.Q) :
    legal Y q w r = true ↔ ∃ a b, Y.delta w.1 q a b ∧
      w.2.1 q a b = w.2.2 ∧ (if w.2.2 then b else a) = r := by
  simp [legal, List.any_eq_true, and_assoc]

def test : WordTable (letters Y).elems.length where
  states := Y.states
  counters := 0
  initial := Y.initial
  legal q i r := legal Y q ((letters Y).read i) r
  priority q _ _ := Y.priority q
  action _ _ _ c := Fin.elim0 c

def stream (t : InputTree l) (f : Addr → Row Y) (δ : Word.Ray) (i : Nat) :
    (letters Y).Id :=
  encode Y (t (Odd.pref δ i)) (f (Odd.pref δ i)) (δ i)

theorem bad_iff (t : InputTree l) (f : Addr → Row Y) :
    Bad Y t f ↔ ∃ δ, (test Y).machine.low (stream Y t f δ) 0 := by
  have step (δ : Word.Ray) (q : Nat → Y.Q) (i : Nat) :
      (test Y).machine.legal (q i) (stream Y t f δ i) (q (i+1)) = true ↔
      ∃ a b, Y.delta (t (Odd.pref δ i)) (q i) a b ∧
        f (Odd.pref δ i) (q i) a b = δ i ∧ (if δ i then b else a) = q (i+1) := by
    change legal Y _ ((letters Y).read (encode Y _ _ _)) _ = true ↔ _
    rw [read_encode,legal_iff]
  constructor
  · rintro ⟨δ,q,h0,trans,par⟩
    exact ⟨δ,q,h0,fun i => (step δ q i).mpr (trans i),par,fun c => Fin.elim0 c⟩
  · rintro ⟨δ,q,h0,trans,par,_⟩
    exact ⟨δ,q,h0,fun i => (step δ q i).mp (trans i),par⟩

end Response
end Index.Guide
