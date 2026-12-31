import Index.Limit.Test

/-! Adam chooses a direction and may deactivate S counters on
increments. A reset or checked reset makes them active again. -/
namespace Index.Limit
open Factor

def track (op : SOp) (on drop : Bool) : Bool :=
  match op with
  | .clear | .checkReset => true
  | .increment => on && !drop
  | .hold => on

def activeOp (op : SOp) (on : Bool) : BOp :=
  if on then
    match op with
    | .clear | .checkReset => .clear
    | .increment => .incrementCheck
    | .hold => .hold
  else .clear

namespace Task
variable (F : Task)
abbrev Mask := Fin F.ns → Bool
abbrev State := F.V × F.Mask
abbrev Response := Bool × F.Mask
abbrev Edge := F.State × F.U × F.Response

def beginAt (x : F.V) : F.State := (x,fun _ => true)
def vertices' : Listing F.State := F.vertices.prod (.arr _ .bool)
def replies : Listing F.Response := Listing.bool.prod (.arr _ .bool)
def edges : Listing F.Edge := F.vertices'.prod (F.moves.prod F.replies)

def can (v : F.State) (u : F.U) :=
  F.legal v.1 u && Listing.bool.elems.all fun d => (List.finRange F.ns).all fun c =>
    !(decide (F.sop v.1 u d c = .checkReset)) || !(v.2 c)
def move (v : F.State) (u : F.U) (d : F.Response) : F.State :=
  (F.next v.1 u d.1,fun c => track (F.sop v.1 u d.1 c) (v.2 c) (d.2 c))

def bOp (c : Fin F.nb) (e : F.Edge) := F.bop e.1.1 e.2.1 e.2.2.1 c
def aOp (c : Fin F.ns) (e : F.Edge) := activeOp (F.sop e.1.1 e.2.1 e.2.2.1 c) (e.1.2 c)

def objective (m : F.Edge → Bool) :=
  ((List.finRange F.nb).all fun c => recQuiet F.edges m (F.bOp c)) &&
  ((!((List.finRange F.ns).all fun c => recQuiet F.edges m (F.aOp c))) ||
    (recParity F.edges m (fun e => F.sp e.1.1 e.2.1 e.2.2.1) &&
     recParity F.edges m (fun e => F.bp e.1.1 e.2.1 e.2.2.1)))

def arena : Arena :=
  letI := F.eq
  letI := Listing.decFunc (Y := Bool) (.fin F.ns)
  { V := F.State
    U := F.U
    D := F.Response
    defaultD := (false,fun _ => false)
    vertices := F.vertices'
    moves := F.moves
    dirs := F.replies
    eq := inferInstance
    eqU := F.eqU
    eqD := inferInstance
    legal := F.can
    next := F.move
    acc := F.objective }

theorem can_iff {v : F.State} {u : F.U} :
    F.can v u = true ↔ F.legal v.1 u = true ∧
      ∀ d c, F.sop v.1 u d c = .checkReset → v.2 c = false := by
  simp only [can, Bool.and_eq_true, List.all_eq_true, Listing.bool.covers, List.mem_finRange,
    forall_const, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  simp [Classical.or_iff_not_imp_left]

theorem accept_iff (v : Nat → F.State) (u : Nat → F.U) (d : Nat → F.Response) :
    F.arena.Accept v u d ↔
      (∀ c, Quiet (fun i => F.bop (v i).1 (u i) (d i).1 c)) ∧
      ((∀ c, Quiet (fun i => activeOp (F.sop (v i).1 (u i) (d i).1 c) ((v i).2 c))) →
       MaxEven (fun i => F.sp (v i).1 (u i) (d i).1) ∧
       MaxEven (fun i => F.bp (v i).1 (u i) (d i).1)) := by
  let z : Nat → F.Edge := fun i => (v i,u i,d i)
  have iff (m : F.Edge → Bool) (seen : Recurs z m) :
      F.objective m = true ↔
        (∀ c, Quiet (fun i => F.bop (v i).1 (u i) (d i).1 c)) ∧
        ((∀ c, Quiet (fun i => activeOp (F.sop (v i).1 (u i) (d i).1 c) ((v i).2 c))) →
         MaxEven (fun i => F.sp (v i).1 (u i) (d i).1) ∧
         MaxEven (fun i => F.bp (v i).1 (u i) (d i).1)) := by
    simp only [objective, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff,Ne, List.all_eq_true, List.mem_finRange, forall_const,
      recQuiet_iff F.edges seen, recParity_iff F.edges seen, aOp, bOp, z]
    rw [Classical.or_iff_not_imp_left,Classical.not_not]
  constructor
  · rintro ⟨m,seen,h⟩
    exact (iff _ seen).mp h
  · classical
    intro h
    let m (e : F.Edge) := decide (Round.Often (fun i => z i = e))
    have seen : Recurs z m := fun e => decide_eq_true_iff
    exact ⟨m,seen,(iff _ seen).mpr h⟩

end Task
end Index.Limit
