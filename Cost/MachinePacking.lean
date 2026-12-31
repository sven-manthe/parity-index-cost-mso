import Cost.MachineProfile

/-! Four independent tuple codings and one unmodified counted set.
Surjectivity is used in the direction determined by each quantifier. -/
namespace Cost.Machine.Shape.Five
open Index Row Row.Binary

variable {α C : Type} (ls : Listing α) (A : Safety α)

def tCodec : Codec (Input α A) :=
  ⟨(alphabet ls).prod A.states,(.start,A.init)⟩

def xCodec : Codec (Choice α) :=
  let b := Listing.bool
  ⟨(b.prod (b.prod b)).prod ((b.prod letters).prod (Instruction.states ls)),
    ((false,false,false),(false,.start),Instruction.init)⟩

noncomputable def uCodec : Codec Query :=
  let replies := (Listing.fin (game.replies+1)).prod Listing.bool
  let line := (Listing.fin game.moves).func replies
  ⟨Listing.bool.prod ((Listing.fin game.states).func line),(false,fun _ _ => (0,false))⟩

noncomputable def pCodec : Codec Reply :=
  ⟨Answer.messages game,dummy []⟩

noncomputable def columns : Listing (Column A) :=
  (tCodec ls A).symbols.prod ((xCodec ls).symbols.prod (uCodec.symbols.prod
    (pCodec.symbols.prod Listing.bool)))

noncomputable def unpack (V : Env) : Word A :=
  fun u => ((tCodec ls A).decode (V .input) u,
    (xCodec ls).decode (V .choice) u,
    uCodec.decode (V .query) u,pCodec.decode (V .path) u,V .size u)

theorem unpack_observed : Observed (unpack ls A) := by
  have one : Observed fun e u => e .size u := by
    have mem : Definable fun e u => e .size u = true := ⟨.member .size,fun _ _ => Iff.rfl⟩
    exact mem.truth (fun _ _ => Iff.rfl)
  exact ((tCodec ls A).observed .input).prod (((xCodec ls).observed .choice).prod
    ((uCodec.observed .query).prod ((pCodec.observed .path).prod one)))

variable [DecidableEq α] (M : System α C)

def Rel (n : Nat) (w : Word A) :=
  Word.Safe w ∧ UnaryFormula.Extra M (Word.raw w) n → Word.Response w

def Quantified (n b : Nat) :=
  ∀ T, ∃ X, ∀ U, ∃ P Z,
    Rel A M n (unpack ls A (assign T X U P Z)) ∧ AtMost (fun u => Z u = true) b

theorem rel_eq (n : Nat) (T X U P Z : Bits) :
    Rel A M n (unpack ls A (assign T X U P Z)) ↔
      Matrix M A n ((tCodec ls A).decode T) ((xCodec ls).decode X)
        (uCodec.decode U) (pCodec.decode P) (fun u => Z u = true) := by
  unfold Rel Word.Safe Word.Response Word.raw Word.run Word.guess Word.query Word.reply Word.counted unpack Matrix
  simp only [assign]

theorem quantified_iff (n b : Nat) : Quantified ls A M n b ↔ Tuples M A n b := by
  classical
  constructor
  · intro test T
    obtain ⟨t,tEq⟩ := (tCodec ls A).onto T
    obtain ⟨x,yes⟩ := test t
    refine ⟨(xCodec ls).decode x,fun U => ?_⟩
    obtain ⟨u,uEq⟩ := uCodec.onto U
    obtain ⟨p,z,h,le⟩ := yes u
    rw [rel_eq,tEq,uEq] at h
    exact ⟨_,_,h,le⟩
  · intro test t
    obtain ⟨X,yes⟩ := test ((tCodec ls A).decode t)
    obtain ⟨x,xEq⟩ := (xCodec ls).onto X
    refine ⟨x,fun u => ?_⟩
    obtain ⟨P,Z,h,le⟩ := yes (uCodec.decode u)
    obtain ⟨p,pEq⟩ := pCodec.onto P
    let z := fun a => decide (Z a)
    have zEq : (fun a => z a = true) = Z := funext fun _ => propext decide_eq_true_iff
    refine ⟨p,z,?_⟩
    rw [rel_eq,xEq,pEq,zEq]
    exact ⟨h,le⟩

end Cost.Machine.Shape.Five
