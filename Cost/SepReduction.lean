import Cost.SepSentence
import Cost.PilotDecision
import Index.Tables
import Index.Least

/-! The route through three blocks, including the final search for
a sufficient bound. Its decision step uses only the Cost-MSO check. -/
namespace Cost.Sep
open Index Index.Factor Cost.Syntax

variable {l : Nat} (X Y : Index.Table l) (lo w : Nat)

def separationSentence : Formula.Closed :=
  sentence ((guidableComplement.build Y.read).game lo w) X.read (guidableComplement.start Y.read)

theorem order : Blocks.InOrder [false,true,false] (separationSentence X Y lo w) :=
  sentence_order ..

theorem at_bound (b : Nat) :
    (separationSentence X Y lo w).eval b Formula.blank ↔
      ∀ t, X.read.accepts t → (guidableComplement.candidate Y.read lo w b).accepts t := by
  exact (sentence_iff ((guidableComplement.build Y.read).game lo w) X.read
    (guidableComplement.start Y.read) (fun t _ =>
      (guidableComplement.build Y.read).binary lo w t) b).trans
    (forall_congr' fun t => imp_congr_right fun _ =>
      (guidableComplement.candidate_iff Y.read lo w b t).symm)

theorem finite_iff :
    Embed.Finite (separationSentence X Y lo w) ↔ ∃ B, Index.Table.separates B X Y lo w := by
  refine Iff.trans ?_ ((guidableComplement.reduction X.read Y.read lo w).symm.trans
    (Index.Table.sep_exists X Y lo w))
  exact exists_congr fun b => sentence_iff ((guidableComplement.build Y.read).game lo w)
    X.read (guidableComplement.start Y.read)
    (fun t _ => (guidableComplement.build Y.read).binary lo w t) b

theorem code_iff :
    Computation.fragment [false,true,false] (Computation.code (separationSentence X Y lo w)) ↔
      ∃ B, Index.Table.separates B X Y lo w :=
  (Computation.fragment_code _ (order X Y lo w)).trans (finite_iff X Y lo w)

theorem check_iff :
    Blocks.check (separationSentence X Y lo w) = true ↔ ∃ B, Index.Table.separates B X Y lo w :=
  (Blocks.three false _ (order X Y lo w)).trans (finite_iff X Y lo w)

/-- Search from zero after the positive decision. The only test
in the loop is ordinary MSO. -/
def firstCap (p : Formula.Closed) (yes : Blocks.check p = true) :=
  Least.find p.fixed (by
    obtain ⟨b,hb⟩ := ((Blocks.check_iff _).mp yes).2
    exact ⟨b,(p.fixed_iff b).mpr hb⟩)

def separate : Option (Index.Table l) :=
  let p := separationSentence X Y lo w
  if h : Blocks.check p = true then
    let b := firstCap p h
    some (Index.Table.write (guidableComplement.candidate Y.read lo w b.val))
  else none

theorem separate_spec :
    match separate X Y lo w with
    | none => ¬ ∃ B, Index.Table.separates B X Y lo w
    | some B => Index.Table.separates B X Y lo w := by
  unfold separate
  dsimp only
  by_cases h : Blocks.check (separationSentence X Y lo w) = true
  · rw [dite_eq_left h]
    let b := firstCap _ h
    apply (Index.Table.sep_read ..).mp
    erw [Index.Table.read_write]
    exact guidableComplement.candidate_sound X.read Y.read lo w b.val
      ((at_bound X Y lo w b.val).mp ((Formula.fixed_iff _ _).mp b.property.1))
  · rw [dite_eq_right h]
    exact fun g => h ((check_iff X Y lo w).mpr g)

end Cost.Sep
