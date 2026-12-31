import Cost.ProjectionChoice
import Cost.MachineVerifierArena
import Cost.ProjectionDecision

namespace Cost.Projection
open Index Index.Round
open Cost.Machine Cost.Machine.Shape Cost.Row

variable {α : Type}

/-- Interface of a finite path-certificate checker for the negation
of the full input guard. -/
structure GuardKit (α : Type) where
  Advice : Type
  advice : Listing Advice
  eq : DecidableEq Advice
  default : Advice
  arena : Arena (Symbol α × Advice)
  bad : ∀ t : Full α, ¬ RawGuard t → ∃ D : List Bool → Advice,
    Nonempty (arena.Plan (fun a => (t a,D a)) 0)
  good : ∀ t : Full α, RawGuard t → ∀ D : List Bool → Advice, ∀ b,
    ¬ Nonempty (arena.Plan (fun a => (t a,D a)) b)

namespace Concrete
variable [DecidableEq α] (symbols : Listing α) (K : GuardKit α)

abbrev Payload := Instruction.Ink × K.Advice
abbrev Letter := Symbol α × Payload K

def payloads : Listing (Payload K) :=
  (Listing.bool.prod Row.Binary.letters).prod K.advice

def alphabet' : Listing (Letter K) := (alphabet symbols).prod (payloads K)

def payload (bits : Code.Decoration (payloads K).elems.length) : Payload K :=
  match (List.finRange (payloads K).elems.length).find? bits with
  | none => ((false,.done),K.default)
  | some i => (payloads K).read i

def payloadCode (a : Payload K) : Code.Decoration (payloads K).elems.length :=
  letI : DecidableEq K.Advice := K.eq
  fun i => decide (i = (payloads K).code a)

omit [DecidableEq α] in
@[simp] theorem payload_roundtrip (a : Payload K) : payload K (payloadCode K a) = a := by
  letI : DecidableEq K.Advice := K.eq
  let j := (payloads K).code a
  have found : (List.finRange (payloads K).elems.length).find? (payloadCode K a) = some j := by
    cases h : (List.finRange (payloads K).elems.length).find? (payloadCode K a) with
    | none =>
      have bad := List.find?_eq_none.mp h j (List.mem_finRange j)
      change ¬decide (j = j) = true at bad
      simp at bad
    | some i =>
      have eq := List.find?_some h
      change decide (i = j) = true at eq
      rw [of_decide_eq_true eq]
  unfold payload
  rw [found]
  exact (payloads K).read_code a

inductive Branch where
  | ordinary | guard | fallback
deriving DecidableEq

def branches : Listing Branch := ⟨[.ordinary,.guard,.fallback],by intro b; cases b <;> simp⟩

def component : Branch → Arena (Letter K)
  | .ordinary => (Instruction.ordinaryArena symbols).pull (fun l => (l.1,l.2.1))
  | .guard => K.arena.pull (fun l => (l.1,l.2.2))
  | .fallback => Fallback.arena (fun l => Fallback.tag l.1)

def arena := Choice.arena branches (component symbols K)

def source : RowSource α (payloads K).elems.length :=
  letI : DecidableEq K.Advice := K.eq
  { game := (arena symbols K).game (alphabet' symbols K)
    root := ((arena symbols K).root (alphabet' symbols K)).2
    label x D := (alphabet' symbols K).code (x,payload K D) }

def annotated (t : Full α) (D : List Bool → Payload K) : List Bool → Letter K :=
  fun a => (t a,D a)

theorem private_iff (t : Index.InputTree (alphabet symbols).elems.length)
    (D : List Bool → Code.Decoration (payloads K).elems.length) (b : Nat) :
    ((source symbols K).source symbols).privateCap t D b ↔
      ∃ i, Nonempty ((component symbols K i).Plan
        (annotated K (rawInput symbols t) (fun a => payload K (D a))) b) := by
  letI : DecidableEq K.Advice := K.eq
  change ((arena symbols K).game (alphabet' symbols K)).Wins
    ((arena symbols K).tree (alphabet' symbols K)
      (annotated K (rawInput symbols t) (fun a => payload K (D a)))) b
    ((arena symbols K).root (alphabet' symbols K)) ↔ _
  exact ((arena symbols K).wins_iff (alphabet' symbols K) _ b).trans Choice.plans_iff

theorem typed_project_iff (t : Full α) (b : Nat) :
    ((source symbols K).source symbols).projectGame (numInput symbols t) b ↔
      ∃ D : List Bool → Payload K, ∃ i,
        Nonempty ((component symbols K i).Plan (annotated K t D) b) := by
  constructor
  · rintro ⟨D,win⟩
    refine ⟨fun a => payload K (D a),?_⟩
    simpa only [raw_num] using (private_iff symbols K _ _ b).mp win
  · rintro ⟨D,i,P⟩
    refine ⟨fun a => payloadCode K (D a),(private_iff symbols K _ _ b).mpr ⟨i,?_⟩⟩
    simpa only [raw_num,payload_roundtrip] using P

theorem fallback_bound (T : Tree (α × Bool)) (a : Addr → Bool)
    (D : List Bool → Payload K) (b : Nat)
    (win : Nonempty ((component symbols K .fallback).Plan (annotated K (encode T a) D) b)) :
    T.len [] ≤ b := by
  obtain ⟨P⟩ := win
  let t := annotated K (encode T a) D
  let classify (l : Letter K) := Fallback.tag l.1
  have root : classify (t []) = .start := rfl
  have row : classify (t [false]) = .row := rfl
  have atRow : Row.Binary.node T [false] = .row [] := rfl
  have along_eq (i : Nat) : along [false] i = List.replicate (i+2) false := by
    change List.replicate 1 false ++ List.replicate (i+1) false = _
    rw [List.replicate_append_replicate]
    congr 1
    omega
  have cells (i : Nat) (hi : i < T.len []) :
      classify (t (List.replicate (i+2) false)) = .cell := by
    rw [← along_eq]
    change Fallback.tag (emit T a (Row.Binary.node T (along [false] i))) = .cell
    rw [cell_at atRow _ (Nat.le_of_lt hi)]
    simp [emit,hi,Fallback.tag]
  have ends : classify (t (List.replicate (T.len [] + 2) false)) = .finish := by
    rw [← along_eq]
    change Fallback.tag (emit T a (Row.Binary.node T (along [false] (T.len [])))) = .finish
    rw [cell_at atRow _ (Nat.le_refl _)]
    simp [emit,Fallback.tag]
  exact Fallback.scan_lower classify t root row cells ends P

theorem correct : (source symbols K).Correct symbols where
  fallback t D := by
    let u := annotated K (rawInput symbols t) (fun a => payload K (D a))
    obtain ⟨n,P⟩ := Fallback.finite (fun x : Letter K => Fallback.tag x.1) u
    exact ⟨n,(private_iff symbols K t D n).mpr ⟨.fallback,P⟩⟩
  outside t bad := by
    obtain ⟨D,P⟩ := K.bad t bad
    exact (typed_project_iff symbols K t 0).mpr
      ⟨fun a => ((false,.done),D a),.guard,
        (Arena.pull_iff K.arena (fun l : Letter K => (l.1,l.2.2)) _ 0).mpr P⟩
  sound T a b D gd win := by
    obtain ⟨U,branch,P⟩ := (typed_project_iff symbols K (encode T a) b).mp ⟨D,win⟩
    have low : H T b := by
      cases branch with
      | ordinary =>
        exact (Instruction.ordinary_cost symbols b T a gd.guard).mp
          ⟨fun u => (U u).1,(Arena.pull_iff (Instruction.ordinaryArena symbols)
            (fun l : Letter K => (l.1,l.2.1)) _ b).mp P⟩
      | guard =>
        exact False.elim (K.good _ ((raw_guard ..).mpr gd) (fun u => (U u).2) b
          ((Arena.pull_iff K.arena (fun l : Letter K => (l.1,l.2.2)) _ b).mp P))
      | fallback => exact H.mono (fallback_bound symbols K T a U b P) (H.finite T)
    exact low gd.guard
  complete T a b X gd l win := by
    have low : H T b := fun _ => ⟨X,l,win⟩
    obtain ⟨D,P⟩ := (Instruction.ordinary_cost symbols b T a gd.guard).mpr low
    exact (typed_project_iff symbols K (encode T a) b).mpr
      ⟨fun u => (D u,K.default),.ordinary,(Arena.pull_iff (Instruction.ordinaryArena symbols)
        (fun l : Letter K => (l.1,l.2.1)) _ b).mpr P⟩

theorem finite_every_pair :
    ∀ t X, ∃ k, ((source symbols K).source symbols).cap t X k :=
  ((source symbols K).source symbols).finite (correct symbols K).fallback

theorem private_cost (t : Index.InputTree (alphabet symbols).elems.length) (b : Nat)
    [Inhabited α] :
    ((source symbols K).source symbols).projectGame t b ↔ FixedCost (rawInput symbols t) b :=
  RowSource.correct_raw (correct symbols K) t b

theorem boundSearch_iff (D : Aut (alphabet symbols).elems.length) :
    (∃ n, ((source symbols K).source symbols).boundSearch D n = true) ↔
      ∃ k, ∀ t, D.accepts t → ((source symbols K).source symbols).project t k :=
  Source.boundSearch_iff _ _

end Concrete
end Cost.Projection
