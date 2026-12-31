import Cost.MachineLocalCount

/-! Local tuple formulas for the two fixed finite-valued costs.
The input tree now carries no run. The structural run is universally
tested, separately from membership in any supplied safety domain.
A common bit chosen with the instructions selects the counter branch. -/
namespace Cost.Machine.Shape.Five.External
open Row Row.Binary

abbrev XLetter (α : Type) := Bool × Choice α
abbrev ULetter := Mode × Query × (Bool × Bool × Bool) × Bool
abbrev Decor (α : Type) := Address → XLetter α
abbrev Request := Address → ULetter

variable {α C : Type} [Inhabited α] [DecidableEq α] (M : System α C) (allow : Bool)
  (t : Full α) (b : Nat)

def UsesCount (X : Decor α) := allow && (X []).1

def Marked (X : Decor α) (U : Request) (P : Address → Reply) (Z : Monadic) :=
  let decoration := fun u => (X u).2
  let query := fun u => (U u).2.1
  safetyLocal structural t (fun u => (U u).1) →
    if UsesCount allow X then
      Failure t (fun u => (decoration u).1) (fun u => (query u).1) ∨
      CountReply t M (fun u => (U u).2.2.1) (fun u => (U u).2.2.2) Z
    else Clear t decoration query P Z

def Required := ∃ X, ∀ U, ∃ P Z, Marked M allow t X U P Z ∧ AtMost Z b

def Cost := FixedCost t b ∨ allow = true ∧ Counter M t b

def join (q : Address → Mode) (V : Address → Query) (B : Branch) (w : Bits) : Request :=
  fun u => (q u,V u,B u,w u)

def empty : Address → Choice α :=
  fun _ => ((false,false,false),(false,.start),Instruction.init)

theorem left (h : Required M allow t b) : Cost M allow t b := by
  by_cases gd : RawGuard t
  · obtain ⟨q,run⟩ := (safety_iff structural t).mpr gd.1
    obtain ⟨X,all⟩ := h
    cases cnt : UsesCount allow X with
    | false =>
      apply Or.inl
      apply point_left _ _ gd
      refine ⟨fun u => (X u).2,fun V => ?_⟩
      obtain ⟨P,Z,marked,small⟩ := all (join q V (fun _ => (false,false,false)) (fun _ => false))
      have ok := marked run
      rw [cnt] at ok
      exact ⟨_,_,ok,small⟩
    | true =>
      refine .inr ⟨(Bool.and_eq_true_iff.mp cnt).1,(local_counter M gd b).mpr ?_⟩
      obtain ⟨W,no⟩ := challenge gd (fun u => (X u).2.1)
      intro B w
      let V : Address → Query := fun u => (W u,fun _ _ => (0,false))
      obtain ⟨_,Z,marked,small⟩ := all (join q V B w)
      have ok := marked run
      rw [cnt,ite_eq_left rfl] at ok
      exact ⟨_,ok.resolve_left no,small⟩
  · exact .inl fun g => False.elim (gd g)

theorem right (h : Cost M allow t b) : Required M allow t b := by
  by_cases st : structural.Accepts t
  · by_cases gd : RawGuard t
    · rcases h with game|⟨yes,low⟩
      · obtain ⟨X,win⟩ := point_right _ _ gd game
        refine ⟨fun u => (false,X u),fun U => ?_⟩
        obtain ⟨P,Z,ok,small⟩ := win (fun u => (U u).2.1)
        refine ⟨P,Z,fun _ => ?_,small⟩
        simpa only [UsesCount,Bool.and_false,Bool.false_eq_true,↓reduceIte] using ok
      · subst allow
        refine ⟨fun u => (true,empty u),fun U => ?_⟩
        obtain ⟨Z,ok,small⟩ := (local_counter M gd b).mp low
          (fun u => (U u).2.2.1) (fun u => (U u).2.2.2)
        exact ⟨dummy,Z,fun _ => .inr ok,small⟩
    · obtain ⟨X,win⟩ := point_outside t b (fun clean =>
        gd ((Projection.Guard.path_guard ..).mpr ⟨st,clean⟩))
      refine ⟨fun u => (false,X u),fun U => ?_⟩
      obtain ⟨P,Z,ok,small⟩ := win (fun u => (U u).2.1)
      refine ⟨P,Z,fun _ => ?_,small⟩
      simpa only [UsesCount,Bool.and_false,Bool.false_eq_true,↓reduceIte] using ok
  · exact ⟨fun u => (false,empty u),fun _ =>
      ⟨dummy,fun _ => False,fun run => False.elim (st ((safety_iff ..).mp ⟨_,run⟩)),
      [],Nat.zero_le _,by simp⟩⟩

theorem required_iff : Required M allow t b ↔ Cost M allow t b :=
  ⟨left M allow t b,right M allow t b⟩

end Cost.Machine.Shape.Five.External
