import Cost.CutOuter
import Cost.BlockOrder
import Cost.FixedDecision

namespace Cost.Syntax.Four
open Index Index.Factor
open Cost.Prefix

variable {x y z u : Nat} (p : Matrix (Names x y z u))

def holdsAt (b : Nat) :=
  ∃ X : Sets x, ∀ Y : Sets y, ∃ Z : Sets z, ∀ U : Sets u,
    p.eval b (fun v => combine (X v) (Y v) (Z v) (U v))

def threshold := finiteCap
  (outer (letters y) (letters z) (xy x y) (xyz x y z) (last p).machine)

def corrected (k : Nat) := (last p).correction
  (((last p).machine.infimum (letters z) (xyz x y z)).down k)

theorem at_corrected {k : Nat} (cap : threshold p ≤ k) :
    holds p ↔ holdsAt p (corrected p k) := by
  constructor
  · intro yes
    obtain ⟨t,h⟩ := outer_witness (letters y) (letters z) (xy x y) (xyz x y z)
      (last p).machine cap ((solve_iff p).mpr yes)
    refine ⟨fun v => (letters x).read (t v),fun Y => ?_⟩
    obtain ⟨Z,hZ⟩ := h Y
    exact ⟨Z,(truth p t Y Z _).mp ((last p).low_to_corrected _ _ hZ)⟩
  · intro yes
    exact ⟨corrected p k,yes⟩

end Cost.Syntax.Four

namespace Cost.Syntax.Blocks
open Index Index.Factor Four
variable (x y z u : Nat) (p : Formula Empty (0+x+y+z+u)) (ok : flat p = true)
include ok

theorem eval_extract (b : Nat) :
    holdsAt (extract p (naming x y z u)) b ↔ (sentence x y z u p).eval b Formula.blank := by
  simp only [holdsAt,sentence,some_iff,every_iff]
  apply exists_congr; intro X
  apply forall_congr'; intro Y
  apply exists_congr; intro Z
  apply forall_congr'; intro U
  rw [extract_iff _ _ _ _ ok]
  let t (v : Addr) := combine (X v) (Y v) (Z v) (U v)
  have e : (fun v => t v ∘ (nil : Var Empty 0 → Names x y z u)) = Formula.blank := by
    funext v i
    cases i with
    | inl a => exact nomatch a
    | inr a => exact Fin.elim0 a
  change p.eval b (fun v => t v ∘ naming x y z u) ↔ _
  rw [naming,append_spec,append_spec,append_spec,append_spec,e]
  exact Iff.rfl

theorem sentence_threshold {k b : Nat}
    (cap : threshold (extract p (naming x y z u)) ≤ k)
    (bound : corrected (extract p (naming x y z u)) k ≤ b) :
    Embed.Finite (sentence x y z u p) ↔ (sentence x y z u p).eval b Formula.blank := by
  constructor
  · intro yes
    have h := (Four.solve_iff _).mp ((solve_iff x y z u p ok).mpr yes)
    have w := (at_corrected _ cap).mp h
    exact Formula.mono _ bound _ ((eval_extract x y z u p ok _).mp w)
  · intro h
    exact ⟨b,h⟩

end Cost.Syntax.Blocks
