import Cost.MachineIndices
import Index.Sharp.Control

/-! Deterministic verifier of public instructions on the binary tree.
At the row head the extra bit guesses the Yes/No choice. The last
digit announces its exceptional bit. The check of that bit waits for
the turn position, when the flags in the entire interval are known.
Only the chosen child receives the previous top symbol. -/
namespace Cost.Machine.Shape.Instruction
open Index Row Row.Binary

abbrev Ink := Bool × Letter

structure Window where
  claim : Bool
  mismatch : Bool
  anchor : Bool
  gap : Bool
  blank : Bool
deriving DecidableEq

def Window.more (w : Window) (flag : Bool) : Window :=
  { w with gap := true, blank := w.blank || !flag }

def Window.accept (w : Window) (y : Bool) : Bool :=
  (if y then w.anchor || w.blank else w.gap) &&
  (w.claim == (w.mismatch || (y && w.anchor && !w.blank)))

abbrev Track (α : Type) := α × Bool

inductive State (α : Type) where
  | branch (prev : Option (Track α))
  | payment
  | before (y : Bool) (prev : Option (Track α))
  | waiting (y : Bool) (top : Track α) (w : Window)
  | tail (y : Bool)
  | via (y : Bool) (top : Option (Track α))
deriving DecidableEq

variable {α : Type}

def windows : Listing Window :=
  let b := Listing.bool
  let ws := b.prod (b.prod (b.prod (b.prod b)))
  ⟨ws.elems.map (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩),
   fun w => List.mem_map.mpr ⟨(w.claim,w.mismatch,w.anchor,w.gap,w.blank),ws.covers _,rfl⟩⟩

def states (ls : Listing α) : Listing (State α) :=
  let xs := ls.prod Listing.bool
  let bs := Listing.bool.prod xs.option
  let ws := Listing.bool.prod (xs.prod windows)
  ⟨[.payment,.tail true,.tail false] ++ xs.option.elems.map .branch ++
    bs.elems.map (fun x => .before x.1 x.2) ++
    ws.elems.map (fun x => .waiting x.1 x.2.1 x.2.2) ++
    bs.elems.map (fun x => .via x.1 x.2), by
    intro q
    simp only [List.mem_append]
    cases q with
    | payment => simp
    | tail y => cases y <;> simp
    | branch z => exact .inl (.inl (.inl (.inr (List.mem_map.mpr ⟨z,xs.option.covers _,rfl⟩))))
    | before y z => exact .inl (.inl (.inr (List.mem_map.mpr ⟨(y,z),bs.covers _,rfl⟩)))
    | waiting y x w => exact .inl (.inr (List.mem_map.mpr ⟨(y,x,w),ws.covers _,rfl⟩))
    | via y z => exact .inr (List.mem_map.mpr ⟨(y,z),bs.covers _,rfl⟩)⟩

def init : State α := .branch none

def State.prev : State α → Option (Track α)
  | .branch z => z
  | _ => none

def checkCell : State α → Letter → Bool
  | .payment,.pay
  | .before ..,.digit false false
  | .before ..,.digit true _
  | .waiting ..,.pass
  | .tail _,.pass => true
  | .waiting y _ w,.turn => w.accept y
  | _,_ => false

def endState : State α → Bool
  | .payment | .tail _ => true
  | _ => false

def check (q : State α) (s : Symbol α) (k : Ink) : Bool :=
  match s with
  | .start => k.2 == .start
  | .row _ => k.2 == .length || k.2 == .test
  | .cell .. => checkCell q k.2
  | .finish => endState q && k.2 == .done
  | .slot _ => match q with
    | .via y _ => k.2 == .slot y
    | _ => false
  | .mark .. => k.2 == .mark
  | .stop | .pad => k.2 == .done

variable [DecidableEq α]

def differs (prev : Option (Track α)) (a : Track α) :=
  match prev with
  | none => false
  | some z => decide (z ≠ a)

def main (flag : Bool) (a : Pair α) : State α → Letter → State α
  | .before y z,.digit true exc =>
    .waiting y a.2 ⟨exc,differs z a.1,!flag,false,false⟩
  | .waiting y _ _,.turn => .tail y
  | .waiting y top w,_ => .waiting y top (w.more flag)
  | q,_ => q

def side : State α → Letter → State α
  | .before y _,_ | .tail y,_ => .via y none
  | .waiting y x _,l => .via y (if l = .turn then some x else none)
  | _,_ => .via false none

def next (q : State α) (s : Symbol α) (k : Ink) (d : Bool) : State α :=
  match s with
  | .row _ => if d then init else
    (if k.2 = .length then .payment else .before k.1 q.prev)
  | .cell _ flag a => if d then side q k.2 else main flag a q k.2
  | .slot b => match q with
    | .via y x => if b && d then init else .branch (if (!d) = y then x else none)
    | _ => init
  | .mark _ _ stop => if d || stop then init else q
  | _ => init

variable (t : Full α) (D : Address → Ink)

def path (u : Address) : Address × State α :=
  u.foldl (fun (v,q) d => (v ++ [d],next q (t v) (D v) d)) ([],init)

def state (u : Address) : State α := (path t D u).2

def Accepts := ∀ u, check (state t D u) (t u) (D u) = true

theorem path_fst (u : Address) : (path t D u).1 = u := by
  induction u using snoc_induction with
  | root => rfl
  | child u d ih =>
    unfold path at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

theorem state_child (u : Address) (d : Bool) :
    state t D (u ++ [d]) = next (state t D u) (t u) (D u) d := by
  have eq := path_fst t D u
  unfold state path at *
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,eq]

end Cost.Machine.Shape.Instruction
