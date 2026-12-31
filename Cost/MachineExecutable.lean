import Cost.Alphabet

/-! Direct decision of the finite private move relation. -/
namespace Cost.Machine.Shape.Instruction
open Index Row Row.Binary

def mainAllowed (l e a f h u : Bool) : Op → Bool
  | .skip => decide (a = u ∧ ¬(l = true ∧ e = true ∧ a = true ∧ f = false ∧ h = true))
  | .pay => decide (f = false ∧ h = false ∧ a = l ∧ (!a) = u)
  | .reset => decide (u = true ∧ ((a = false) ↔ (e = true)) ∧ l = true)

theorem main_allowed (l e a f h u : Bool) (o : Op) :
    mainAllowed l e a f h u o = true ↔ Main l (e = true) a f h u o := by
  constructor
  · cases o <;> simp only [mainAllowed,decide_eq_true_eq]
    · rintro ⟨rfl,ok⟩; exact .skip ok
    · rintro ⟨fr,lo,src,rfl⟩; exact .pay fr lo src
    · rintro ⟨rfl,eq,last⟩; exact .reset last eq
  · intro step
    cases step with
    | skip ok => exact decide_eq_true (And.intro rfl ok)
    | pay fr lo src => exact decide_eq_true (And.intro fr ⟨lo,src,rfl⟩)
    | reset last eq => exact decide_eq_true (And.intro rfl ⟨eq,last⟩)

def sideAllowed (a f h y : Bool) : Op → Bool
  | .pay => decide (f = false ∧ h = true ∧ y = true)
  | .reset => decide (f = true ∧ y = false)
  | .skip => decide (f = true ∧ a = false)

theorem side_allowed (a f h y : Bool) (o : Op) :
    sideAllowed a f h y o = true ↔ Side a f h y o := by
  constructor
  · cases o <;> simp only [sideAllowed,decide_eq_true_eq]
    · rintro ⟨fr,src⟩; exact .skip fr src y
    · rintro ⟨fr,hi,rfl⟩; exact .pay fr hi
    · rintro ⟨fr,rfl⟩; exact .reset fr
  · intro step
    cases step with
    | skip fr src => exact decide_eq_true (And.intro fr src)
    | pay fr hi => exact decide_eq_true (And.intro fr ⟨hi,rfl⟩)
    | reset fr => exact decide_eq_true (And.intro fr rfl)

def allowed : Letter → St → Bool → Op → Bool → St → Bool
  | .start,.start,_,.skip,false,.row _ => true
  | .length,.row _,_,.skip,false,.count => true
  | .pay,.count,_,.pay,false,.count => true
  | .test,.row a,_,.skip,false,.digit u false => a == u
  | .digit false false,.digit a f,h,o,false,.digit u g =>
      decide (g = (f || !h)) && mainAllowed false false a f h u o
  | .digit true e,.digit a f,h,o,false,.route u => mainAllowed true e a f h u o
  | .digit ..,.digit a f,h,o,true,.side _ y => sideAllowed a f h y o
  | .pass,.route a,_,.skip,false,.route u => a == u
  | .turn,.route a,_,.skip,true,.main u => a == u
  | .slot y,.main a,_,.skip,d,.mark u => decide (a = u ∧ d = (!y))
  | .slot _,.side a y,_,.skip,d,.mark u => decide (a = u ∧ d = (!y))
  | .mark,.mark a,_,.skip,false,.row u => a == u
  | _,_,_,_,_,_ => false
theorem allowed_iff (l s h o d v) : allowed l s h o d v = true ↔ Rule l s h o d v := by
  constructor
  · intro test
    unfold allowed at test
    split at test
    · exact .split
    · exact .length
    · exact .pay
    · cases beq_iff_eq.mp test; exact .test
    · rw [Bool.and_eq_true,decide_eq_true_eq,main_allowed] at test
      obtain ⟨rfl,ok⟩ := test
      exact .more (by simpa using ok)
    · exact .last ((main_allowed ..).mp test)
    · exact .side ((side_allowed ..).mp test)
    · cases beq_iff_eq.mp test; exact .pass
    · cases beq_iff_eq.mp test; exact .turn
    · obtain ⟨rfl,rfl⟩ := of_decide_eq_true test
      exact .main
    · obtain ⟨rfl,rfl⟩ := of_decide_eq_true test
      exact .via
    · cases beq_iff_eq.mp test; exact .mark
    · contradiction
  · intro rule
    cases rule with
    | more step => simpa [allowed,main_allowed] using step
    | last step => exact (main_allowed ..).mpr step
    | @side last exc a f hi o y u step => cases last <;> cases exc <;> exact (side_allowed ..).mpr step
    | _ => simp [allowed]

def listed (l : Letter) (s : Fin game.states) (m : game.Move) (d : game.Reply) :=
  allowed l (dec Row.Binary.states s) (read m) (out d).2.2 (out d).1 (out d).2.1

theorem listed_iff (l s m d) : listed l s m d = true ↔ game.offered (enc letters l) s m d = true := by
  classical
  simp [listed,allowed_iff,game,Row.Binary.read]

end Cost.Machine.Shape.Instruction
