import Cost.MachineLocalGuard
import Cost.MachineVerifierMain
import Cost.MachineContext

/-! The finite tuples preceding the one counted set. The universal
input contains the safety run. The instruction tuple contains both a
branch and a verifier run. The two parts of the universal challenge
are independent, so on the guard a challenge defeating the branch
can be combined with any marked table. -/
namespace Cost.Machine.Shape.Five
open Row Row.Binary

variable {α C : Type} [DecidableEq α]

abbrev Input (α : Type) (A : Safety α) := Symbol α × A.S
abbrev Choice (α : Type) := (Bool × Bool × Bool) × Instruction.Ink × Instruction.State α
abbrev TableLetter (G : Game) := Fin G.states → G.Move → G.Reply × Bool
abbrev Query := Bool × TableLetter game
abbrev Reply := Answer.Message game

def table {G : Game} (U : Address → TableLetter G) : G.Table :=
  ⟨fun p m => (U p.1 p.2 m).1,fun p m => (U p.1 p.2 m).2⟩

def row {G : Game} (U : G.Table) : Address → TableLetter G :=
  fun u s m => (U.reply (u,s) m,U.flag (u,s) m)

def safetyLocal (A : Safety α) (t : Full α) (q : Address → A.S) :=
  q [] = A.init ∧ ∀ u, A.check (q u) (t u) = true ∧
    ∀ d, q (u ++ [d]) = A.next (q u) (t u) d

def instructions (t : Full α) (D : Address → Instruction.Ink)
    (q : Address → Instruction.State α) :=
  q [] = Instruction.init ∧ ∀ u, Instruction.check (q u) (t u) (D u) = true ∧
    ∀ d, q (u ++ [d]) = Instruction.next (q u) (t u) (D u) d

omit [DecidableEq α] in
theorem safety_iff (A : Safety α) (t : Full α) :
    (∃ q, safetyLocal A t q) ↔ A.Accepts t := by
  constructor
  · rintro ⟨q,st,all⟩ u
    have eq (v) : A.state t v = q v := by
      induction v using snoc_induction with
      | root => exact st.symm
      | child v d ih => rw [A.state_child,ih,(all v).2]
    rw [eq]
    exact (all u).1
  · exact fun h => ⟨A.state t,rfl,fun u => ⟨h u,A.state_child t u⟩⟩

theorem instructions_iff (t : Full α) (D : Address → Instruction.Ink) :
    (∃ q, instructions t D q) ↔ Instruction.Accepts t D := by
  constructor
  · rintro ⟨q,st,all⟩ u
    have eq (v) : Instruction.state t D v = q v := by
      induction v using snoc_induction with
      | root => exact st.symm
      | child v d ih => rw [Instruction.state_child,ih,(all v).2]
    rw [eq]
    exact (all u).1
  · exact fun h => ⟨Instruction.state t D,rfl,fun u => ⟨h u,Instruction.state_child t D u⟩⟩

def privateTree (D : Address → Instruction.Ink) := code (fun u => (D u).2)

def Clear (t : Full α) (X : Address → Choice α)
    (U : Address → Query) (P : Address → Reply) (Z : Monadic) :=
  let D := fun u => (X u).2.1
  let V := privateTree D
  let R := table (G := game) (fun u => (U u).2)
  Failure t (fun u => (X u).1) (fun u => (U u).1) ∨
    (instructions t D (fun u => (X u).2.2) ∧
     (Game.Valid V R → Answer.Local V R start.2 Z P))

def point (t : Full α) (b : Nat) :=
  ∃ X, ∀ U, ∃ P Z, Clear t X U P Z ∧ AtMost Z b

def dummy : Address → Reply :=
  fun _ => (false,false,⟨start.2,move false,.work,false⟩)

theorem point_outside (t : Full α) (b : Nat) (bad : ¬ ∀ δ, Projection.Guard.Clean t δ) :
    point t b := by
  obtain ⟨B,h⟩ := outside bad
  exact ⟨fun u => (B u,(false,.start),Instruction.init),fun U =>
    ⟨dummy,fun _ => False,.inl (h _),[],Nat.zero_le _,by simp⟩⟩

theorem point_left [Inhabited α] (t : Full α) (b : Nat) (guard : RawGuard t) (h : point t b) :
    FixedCost t b := by
  obtain ⟨X,all⟩ := h
  obtain ⟨W,fail⟩ := challenge guard (fun u => (X u).1)
  let D := fun u => (X u).2.1
  have good (R : game.Table) :
      ∃ P Z, instructions t D (fun u => (X u).2.2) ∧
        (Game.Valid (privateTree D) R → Answer.Local (privateTree D) R start.2 Z P) ∧ AtMost Z b := by
    obtain ⟨P,Z,clear,small⟩ := all (fun u => (W u,row R u))
    obtain ⟨recorded,path⟩ := clear.resolve_left fail
    exact ⟨P,Z,recorded,path,small⟩
  obtain ⟨_,_,recorded,_⟩ := good ⟨fun _ _ => 0,fun _ _ => false⟩
  have accept := (instructions_iff t D).mp ⟨_,recorded⟩
  have win : Game.Wins (privateTree D) b start := by
    apply (Answer.local_wins b _ start.2).mpr
    intro R valid
    obtain ⟨P,Z,_,path,small⟩ := good R
    exact ⟨P,Z,path valid,small⟩
  apply (fixed_parse ..).mpr
  intro _ _
  rw [reconstruct guard.1 guard.2.1] at accept
  obtain ⟨dec,l,eq⟩ := Instruction.sound _ _ D accept
  exact ⟨dec,l,by simpa only [privateTree,eq,joint] using win⟩

theorem point_right [Inhabited α] (t : Full α) (b : Nat) (guard : RawGuard t)
    (h : FixedCost t b) : point t b := by
  have localGuard := (raw_guard (parse t) (starts t)).mp ((reconstruct guard.1 guard.2.1) ▸ guard)
  obtain ⟨dec,l,win⟩ := (fixed_parse ..).mp h guard localGuard.guard
  obtain ⟨D,ok,eq⟩ := Instruction.complete (parse t) (starts t) dec l
  rw [← reconstruct guard.1 guard.2.1] at ok
  obtain ⟨q,recorded⟩ := (instructions_iff ..).mpr ok
  have wins : Game.Wins (privateTree D) b ([],start.2) := by
    change Game.Wins (privateTree D) b start
    simpa only [privateTree,eq,joint] using win
  refine ⟨fun u => ((false,false,false),D u,q u),fun U => ?_⟩
  let R := table (G := game) (fun u => (U u).2)
  by_cases v : Game.Valid (privateTree D) R
  · obtain ⟨P,Z,path,small⟩ := (Answer.local_wins ..).mp wins R v
    exact ⟨P,Z,.inr ⟨recorded,fun _ => path⟩,small⟩
  · exact ⟨dummy,fun _ => False,.inr ⟨recorded,fun e => False.elim (v e)⟩,
      [],Nat.zero_le _,by simp⟩

variable (M : System α C) (A : Safety α)

def Matrix (n : Nat) (T : Address → Input α A) (X : Address → Choice α)
    (U : Address → Query) (P : Address → Reply) (Z : Monadic) :=
  let t := fun u => (T u).1
  safetyLocal A t (fun u => (T u).2) ∧ UnaryFormula.Extra M t n → Clear t X U P Z

def Tuples (n b : Nat) :=
  ∀ T, ∃ X, ∀ U, ∃ P Z, Matrix M A n T X U P Z ∧ AtMost Z b

theorem tuples_iff [Inhabited α] (sh : ∀ t, A.Accepts t → structural.Accepts t) (n b : Nat) :
    Tuples M A n b ↔
      ∀ t, A.Accepts t → UnaryFormula.Extra M t n → FixedCost t b := by
  constructor
  · intro test t safe extra
    by_cases gd : RawGuard t
    · apply point_left _ _ gd
      obtain ⟨q,run⟩ := (safety_iff ..).mpr safe
      obtain ⟨X,h⟩ := test (fun u => (t u,q u))
      refine ⟨X,fun U => ?_⟩
      obtain ⟨P,Z,clear,small⟩ := h U
      exact ⟨P,Z,clear ⟨run,extra⟩,small⟩
    · exact fun g => False.elim (gd g)
  · intro h T
    let t := fun u => (T u).1
    by_cases good : safetyLocal A t (fun u => (T u).2) ∧ UnaryFormula.Extra M t n
    · have safe := (safety_iff A t).mp ⟨_,good.1⟩
      have yes : point t b := by
        by_cases gd : RawGuard t
        · exact point_right t b gd (h t safe good.2)
        · exact point_outside t b (fun clean =>
            gd ((Projection.Guard.path_guard ..).mpr ⟨sh t safe,clean⟩))
      obtain ⟨X,test⟩ := yes
      refine ⟨X,fun U => ?_⟩
      obtain ⟨P,Z,clear,small⟩ := test U
      exact ⟨P,Z,fun _ => clear,small⟩
    · exact ⟨fun _ => ((false,false,false),(false,.start),Instruction.init),
        fun _ => ⟨dummy,fun _ => False,fun e => False.elim (good e),[],Nat.zero_le _,by simp⟩⟩

def domain (p : List Pilot.Op) (m : Nat) := safety (TM.row p m relaxed)

open Classical in
theorem exact (p : List Pilot.Op) (m n b : Nat) :
    Tuples (TM.system p m) (domain p m) n b ↔ Four (safety (singles p m n)) b := by
  rw [tuples_iff,four_iff]
  · constructor
    · intro yes t safe
      by_cases gd : RawGuard t
      · obtain ⟨base,extra⟩ := (safety_context p m n t gd).mp safe
        exact yes t base extra
      · exact fun g => False.elim (gd g)
    · intro yes t base extra
      by_cases gd : RawGuard t
      · exact yes t ((safety_context p m n t gd).mpr ⟨base,extra⟩)
      · exact fun g => False.elim (gd g)
  · intro t h
    exact ((Safety.both_iff structural t _).mp h).1

end Cost.Machine.Shape.Five
