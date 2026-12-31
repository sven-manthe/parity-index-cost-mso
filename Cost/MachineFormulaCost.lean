import Cost.MachineMarkedView

/-! A fixed two-variable first-order matrix for each external cost.
The five set names are the free input and four quantified sets.
Only the final set is counted. -/
namespace Cost.Machine.Shape.Five.External
open Index Row Row.Binary

variable {α C : Type} (ls : Listing α)

def raw : Codec (Symbol α) := ⟨alphabet ls,.start⟩
def decor : Codec (XLetter α) := ⟨Listing.bool.prod (xCodec ls).symbols,(false,empty [])⟩
noncomputable def request : Codec ULetter :=
  let b := Listing.bool
  ⟨modes.prod (uCodec.symbols.prod ((b.prod (b.prod b)).prod b)),
    (.start,uCodec.default,(false,false,false),false)⟩

noncomputable def bundles : Listing (Bundle α) :=
  (raw ls).symbols.prod ((decor ls).symbols.prod (request.symbols.prod
    (pCodec.symbols.prod Listing.bool)))

noncomputable def read (V : Env) : Data α :=
  fun u => ((raw ls).decode (V .input) u,(decor ls).decode (V .choice) u,
    request.decode (V .query) u,pCodec.decode (V .path) u,V .size u)

theorem observed : Observed (read ls) := by
  have one : Observed fun e u => e .size u := by
    have mem : Definable fun e u => e .size u = true := ⟨.member .size,fun _ _ => Iff.rfl⟩
    exact mem.truth (fun _ _ => Iff.rfl)
  exact ((raw ls).observed .input).prod (((decor ls).observed .choice).prod
    ((request.observed .query).prod ((pCodec.observed .path).prod one)))

def Value (F : FO) (T : Bits) (b : Nat) :=
  ∃ X, ∀ U, ∃ P Z,
    F.eval (assign T X U P Z) (fun _ => []) ∧ AtMost (fun u => Z u = true) b

variable [Inhabited α] [DecidableEq α] (M : System α C) (allow : Bool)

theorem formula :
    ∃ F : Unary, ∀ T X U P Z,
      F.close.eval (assign T X U P Z) (fun _ => []) ↔
        Marked M allow ((raw ls).decode T) ((decor ls).decode X)
          (request.decode U) (pCodec.decode P) (fun u => Z u = true) := by
  obtain ⟨F,eq⟩ := (observed ls).invariant (bundles ls)
    (Condition M allow) (fun h => invariant M allow h)
  refine ⟨F,fun T X U P Z => ?_⟩
  rw [Unary.closed,eq]
  unfold Condition t x query path z read
  simp only [assign]

theorem compiled :
    ∃ F : Unary, ∀ T b, Value F.close T b ↔ Cost M allow ((raw ls).decode T) b := by
  classical
  obtain ⟨F,eq⟩ := formula ls M allow
  refine ⟨F,fun T b => ?_⟩
  rw [← required_iff]
  constructor
  · rintro ⟨X,test⟩
    refine ⟨(decor ls).decode X,fun u => ?_⟩
    obtain ⟨U,hu⟩ := request.onto u
    obtain ⟨P,Z,yes,small⟩ := test U
    rw [eq,hu] at yes
    exact ⟨_,_,yes,small⟩
  · rintro ⟨x,test⟩
    obtain ⟨X,hx⟩ := (decor ls).onto x
    refine ⟨X,fun U => ?_⟩
    obtain ⟨p,z,yes,small⟩ := test (request.decode U)
    obtain ⟨P,hp⟩ := pCodec.onto p
    let Z := fun u => decide (z u)
    have hz : (fun u => Z u = true) = z := funext fun _ => propext decide_eq_true_iff
    refine ⟨P,Z,?_⟩
    rw [eq,hx,hp,hz]
    exact ⟨yes,small⟩

theorem fixed :
    ∃ H J : Unary, ∀ T b,
      (Value H.close T b ↔ FixedCost ((raw ls).decode T) b) ∧
      (Value J.close T b ↔ Minimum M ((raw ls).decode T) b) := by
  obtain ⟨H,h⟩ := compiled ls M false
  obtain ⟨J,j⟩ := compiled ls M true
  exact ⟨H,J,fun T b => ⟨by simpa [Cost] using h T b,
    by simpa [Cost,Minimum] using j T b⟩⟩

end Cost.Machine.Shape.Five.External
