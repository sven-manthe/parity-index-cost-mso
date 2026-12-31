import Cost.MachineDomain
import Cost.Binary

/-! Deterministic safety tests on full binary trees.
The structural test checks the shape, first positions, unit bits,
permitted stops and padding. It allows infinite position chains.
The domain test additionally starts a fresh deterministic scanner
at each round and requires acceptance at each end node. -/
namespace Cost.Machine.Shape
open Index Row Row.Binary

inductive Symbol (α : Type) where
  | start
  | row (restart : Bool)
  | cell (first flag : Bool) (pair : Pair α)
  | finish
  | slot (first : Bool)
  | mark (yes one stop : Bool)
  | stop
  | pad
deriving DecidableEq

variable {α β : Type}

def alphabet (ls : Listing α) : Listing (Symbol α) :=
  let track := ls.prod .bool
  let cells := (.prod .bool (.prod .bool (track.prod track)) :
    Listing (Bool × Bool × Pair α))
  let marks := (.prod .bool (.prod .bool .bool) : Listing (Bool × Bool × Bool))
  let plain : List (Symbol α) :=
    [.start,.row true,.row false,.finish,.slot true,.slot false,.stop,.pad]
  ⟨plain ++ cells.elems.map (fun x => .cell x.1 x.2.1 x.2.2) ++
    marks.elems.map (fun x => .mark x.1 x.2.1 x.2.2), by
    intro a
    cases a with
    | cell b f x =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(b,f,x),cells.covers _,rfl⟩))
    | mark y u s =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(y,u,s),marks.covers _,rfl⟩)
    | row b | slot b => cases b <;> simp [plain]
    | _ => simp [plain]⟩

abbrev Full (α : Type) := Address → Symbol α

/-- All constraints are pointwise on the unique run. -/
structure Safety (α : Type) where
  S : Type
  states : Listing S
  eq : DecidableEq S
  init : S
  check : S → Symbol α → Bool
  next : S → Symbol α → Bool → S

theorem snoc_induction {X : Type} {P : List X → Prop} (root : P [])
    (child : ∀ u d, P u → P (u ++ [d])) (u : List X) : P u := by
  suffices h : ∀ v : List X, P v.reverse by simpa using h u.reverse
  intro v
  induction v with
  | nil => exact root
  | cons d l ih => simpa using child l.reverse d ih

namespace Safety
variable (A : Safety α) (t : Full α)

def path (u : Address) : Address × A.S :=
  u.foldl (fun (v,q) d => (v ++ [d],A.next q (t v) d)) ([],A.init)

def state (u : Address) : A.S := (A.path t u).2

def Accepts := ∀ u, A.check (A.state t u) (t u) = true

theorem path_fst (u : Address) : (A.path t u).1 = u := by
  induction u using snoc_induction with
  | root => rfl
  | child u d ih =>
    unfold path at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]

theorem state_child (u : Address) (d : Bool) :
    A.state t (u ++ [d]) = A.next (A.state t u) (t u) d := by
  have eq := A.path_fst t u
  unfold state path at *
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,eq]

def both (B : Safety α) : Safety α where
  S := A.S × B.S
  states := A.states.prod B.states
  eq := by letI := A.eq; letI := B.eq; exact inferInstance
  init := (A.init,B.init)
  check q a := A.check q.1 a && B.check q.2 a
  next q a d := (A.next q.1 a d,B.next q.2 a d)

theorem both_iff (B : Safety α) :
    (A.both B).Accepts t ↔ A.Accepts t ∧ B.Accepts t := by
  have eq (u : Address) : (A.both B).state t u = (A.state t u,B.state t u) := by
    induction u using snoc_induction with
    | root => rfl
    | child u d ih => rw [state_child,state_child,state_child,ih]; rfl
  have test (u : Address) : (A.both B).check ((A.both B).state t u) (t u) = true ↔
      A.check (A.state t u) (t u) = true ∧ B.check (B.state t u) (t u) = true := by
    rw [eq]
    exact Iff.of_eq (Bool.and_eq_true _ _)
  exact (forall_congr' test).trans forall_and

end Safety

/-- At a cell and its slot, 'clear' records that every strictly
earlier cell was flagged. A Yes is unit exactly in that case. -/
inductive Mode where
  | start
  | row (first : Bool)
  | cell (first clear : Bool)
  | slot (first clear : Bool)
  | mark (yes one : Bool)
  | stop
  | pad
deriving DecidableEq

def modes : Listing Mode :=
  ⟨[.start,.row true,.row false,
    .cell true true,.cell true false,.cell false true,.cell false false,
    .slot true true,.slot true false,.slot false true,.slot false false,
    .mark true true,.mark true false,.mark false true,.mark false false,.stop,.pad], by
      intro q
      cases q <;> repeat' first | (rename_i b; cases b) | simp⟩

def good : Mode → Symbol α → Bool
  | .start,.start | .row _,.row _ | .cell false _,.finish | .stop,.stop | .pad,.pad => true
  | .cell b _,.cell c _ _ | .slot b _,.slot c => decide (b = c)
  | .mark y u,.mark z v s => decide (y = z ∧ u = v ∧ (s = true → u = true))
  | _,_ => false

def advance : Mode → Symbol α → Bool → Mode
  | .start,_,false => .row true
  | .row _,_,false => .cell true true
  | .cell b u,.cell _ f _,d => if d then .slot b u else .cell false (u && f)
  | .slot b u,_,d => if b && d then .pad else .mark (!d) (!d && u)
  | .mark ..,.mark _ _ s,false => if s then .stop else .row false
  | _,_,_ => .pad

def structural : Safety α := ⟨Mode,modes,inferInstance,.start,good,advance⟩

abbrev phase (t : Full α) (u : Address) : Mode := structural.state t u

theorem advance_phase (t : Full α) (u : Address) (d : Bool) :
    phase t (u ++ [d]) = advance (phase t u) (t u) d :=
  Safety.state_child ..

abbrev Scans (α : Type) := Bool → Scanner (Pair α)
abbrev Register (A : Scans α) := Bool × Bool × (A true).S × (A false).S

variable (A : Scans α)

def initial (first res : Bool) : Register A :=
  (first,res,(A true).init,(A false).init)

def readRow (q : Register A) : Symbol α → Bool → Register A
  | .start,false => initial A true false
  | .row b,false => initial A false b
  | .cell _ _ a,false =>
      (false,q.2.1,(A true).step q.2.2.1 a,(A false).step q.2.2.2 a)
  | _,_ => initial A false false

def endCheck (q : Register A) : Symbol α → Bool
  | .row res => !q.1 || res
  | .finish => if q.2.1 then (A true).final q.2.2.1 else (A false).final q.2.2.2
  | _ => true

def scans : Safety α where
  S := Register A
  states := .prod .bool (.prod .bool ((A true).states.prod (A false).states))
  eq := by letI := (A true).eq; letI := (A false).eq; exact inferInstance
  init := initial A false false
  next := readRow A
  check := endCheck A

def safety : Safety α := structural.both (scans A)

/-- A finite safety test does not enforce termination of the chains.
These obligations are separate from safety acceptance. -/
def along (u : Address) (h : Nat) := u ++ List.replicate (h+1) false

theorem along_zero (u : Address) : along u 0 = u ++ [false] := rfl
theorem along_succ (u : Address) (h : Nat) :
    along u (h+1) = along u h ++ [false] := by
  unfold along
  rw [List.replicate_succ',List.append_assoc]

def Chains (t : Full α) :=
  ∀ u b, t u = .row b → ∃ h, t (along u h) = .finish

def allFlags (T : Tree (α × Bool)) (r : Addr) : Nat → Bool
  | 0 => true
  | h+1 => allFlags T r h && T.flag r h

theorem allFlags_iff (T : Tree (α × Bool)) (r : Addr) (h : Nat) :
    allFlags T r h = true ↔ ∀ i < h, T.flag r i = true := by
  induction h with
  | zero => simp [allFlags]
  | succ h ih => rw [allFlags,Bool.and_eq_true,ih,Nat.forall_lt_succ_right]

theorem unit_iff (T : Tree (α × Bool)) (r : Addr) (e : Mark) :
    (e.yes && allFlags T r e.slot) = true ↔ e.yes = true ∧ Effective T r e 1 := by
  obtain ⟨y,h⟩ := e
  cases y with
  | false => simp
  | true =>
    simp [Effective,allFlags_iff]
    <;> intro i hi
    <;> omega

/-- All local parts of the input guard. -/
structure Local (T : Tree (α × Bool)) : Prop where
  pos : ∀ r, Live T r → 0 < T.len r
  stop : ∀ r e, Live T r → Valid T r e → T.stop r e →
    e.yes = true ∧ Effective T r e 1

variable (T : Tree (α × Bool)) (restart : Addr → Bool)

open Classical in
noncomputable def emit : Node → Symbol α
  | .start => .start
  | .pad => .pad
  | .stop => .stop
  | .row r => .row (restart r)
  | .cell r h =>
      if h < T.len r then .cell (decide (h = 0)) (T.flag r h) (T.bot r h,T.top r h)
      else .finish
  | .slot _ h => .slot (decide (h = 0))
  | .mark r e => .mark e.yes (e.yes && allFlags T r e.slot) (decide (T.stop r e))

noncomputable def encode (u : Address) := emit T restart (node T u)

def Reads := restart [] = true ∧ ∀ r, Live T r →
  (A (restart r)).Accepts (zip (T.bot r) (T.top r)) (T.len r)

end Cost.Machine.Shape
