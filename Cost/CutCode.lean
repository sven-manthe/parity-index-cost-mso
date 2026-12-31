import Cost.CutPositive
import Cost.PilotSyntax

namespace Cost.Size
open Cost.Syntax
open Pilot Pilot.Finite

/-- Each constructor contributes exactly one token, including the
boundary between the cost formula and an ordinary MSO subformula. -/
theorem ordinary_length {k : Nat} (p : MSO Empty k) :
    (Cost.Computation.ordinary p).length = weight p := by
  induction p <;> simp [Cost.Computation.ordinary,weight, *,
    Nat.add_comm]

theorem formula_length {k : Nat} (p : Formula Empty k) :
    (Cost.Computation.word p).length = weightF p := by
  induction p <;> simp [Cost.Computation.word,weightF,ordinary_length, *,
    Nat.add_comm]

theorem weightF_major {X : Type 1} {e : X → Store} {n : Nat} {k : X → Nat}
    (p : ∀ i, Formula Empty (k i)) (code : Builds e n (fun i => Cost.Computation.code (p i))) :
    Major e n (fun i => weightF (p i)) :=
  (major code).mono (fun i => (formula_length (p i)) ▸ len_le (Cost.Computation.word (p i)))

end Cost.Size
