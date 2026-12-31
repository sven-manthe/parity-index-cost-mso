import Cost.ProjectionArena

namespace Cost.Projection.Fallback
open Index Index.Round
open Cost

inductive Tag where
  | start | row | cell | finish | other
deriving DecidableEq

inductive St where
  | start | row (pay : Bool) | cells (pay : Bool)
deriving DecidableEq

def states : Listing St :=
  ⟨[.start,.row false,.row true,.cells false,.cells true],by
    intro q
    cases q with
    | start => simp
    | row p | cells p => cases p <;> simp⟩

def tag {α : Type} : Cost.Machine.Shape.Symbol α → Tag
  | .start => .start
  | .row _ => .row
  | .cell .. => .cell
  | .finish => .finish
  | _ => .other

def admissible : Tag → St → Bool
  | .finish,.cells false => false
  | _,_ => true

def outcome : Tag → St → Bool → Option (Bool × St × Op)
  | .start,.start,pay => some (false,.row pay,.skip)
  | .row,.row pay,_ => some (false,.cells pay,.skip)
  | .cell,.cells pay,_ => some (false,.cells pay,if pay then .pay else .skip)
  | _,_,_ => none

abbrev arena {L : Type} (classify : L → Tag) : Arena L where
  Q := St
  M := Bool
  states := states
  moves := .bool
  eqQ := inferInstance
  eqM := inferInstance
  start := .start
  enabled x q _ := admissible (classify x) q
  offered x q m r := decide (outcome (classify x) q m = some r)

variable {L : Type} (classify : L → Tag) (t : List Bool → L)

def position (pay : Bool) (i : Nat) : (arena classify).Vertex :=
  ((List.replicate i false,match i with | 0 => .start | 1 => .row pay | _+2 => .cells pay),
    if pay then 2*(i-2) else 0)

def nextReply (pay : Bool) (i : Nat) : (arena classify).Reply :=
  match i with
  | 0 => (false,.row pay,.skip)
  | 1 => (false,.cells pay,.skip)
  | _+2 => (false,.cells pay,if pay then .pay else .skip)

private theorem next_position (pay : Bool) (i : Nat) :
    position classify pay (i+1) =
      (arena classify).advance (position classify pay i) (nextReply classify pay i) := by
  cases i with
  | zero => cases pay <;> simp [position,nextReply,Arena.advance,Op.pack,Op.act]
  | succ i =>
    cases i with
    | zero => cases pay <;> simp [position,nextReply,Arena.advance,Op.pack,Op.act]
    | succ i =>
      have addr (n : Nat) : List.replicate (n+1) false = List.replicate n false ++ [false] :=
        (List.replicate_append_replicate (n := n) (m := 1) (a := false)).symm
      cases pay <;> simp [position,nextReply,Arena.advance,Op.pack,Op.act,addr] <;> omega

private theorem position_bill (pay : Bool) (i : Nat) :
    (position classify pay i).2 / 2 = if pay then i-2 else 0 := by
  cases pay <;> simp [position]

private theorem position_even (pay : Bool) (i : Nat) :
    (position classify pay i).2 % 2 = 0 := by
  cases pay <;> simp [position]

theorem length_scan {n : Nat}
    (ends : classify (t (List.replicate (n+2) false)) ≠ .cell) :
    Nonempty ((arena classify).Plan t n) := by
  let v := position classify true
  refine (arena classify).linear (fun i => i ≤ n+2) v (fun _ => true) rfl (by omega) ?_ ?_ ?_
  · intro i hi
    have bill : (v i).2 / 2 ≤ n := by
      change (position classify true i).2 / 2 ≤ n
      rw [position_bill]
      simp only [↓reduceIte]
      omega
    refine ⟨bill,?_⟩
    cases i with
    | zero =>
      change admissible (classify (t [])) .start = true
      cases classify (t []) <;> rfl
    | succ i =>
      cases i with
      | zero =>
        change admissible (classify (t [false])) (.row _) = true
        cases classify (t [false]) <;> rfl
      | succ i =>
        change admissible (classify (t (List.replicate (i+2) false))) (.cells true) = true
        cases classify (t (List.replicate (i+2) false)) <;> rfl
  · intro i r hi offer
    have offered := of_decide_eq_true offer
    have token : r = nextReply classify true i := by
      cases i with
      | zero => cases h : classify (t []) <;> simp [v,position,outcome,h,nextReply] at offered ⊢; exact offered.symm
      | succ i =>
        cases i with
        | zero => cases h : classify (t [false]) <;> simp [v,position,outcome,h,nextReply] at offered ⊢; exact offered.symm
        | succ i =>
          change outcome (classify (t (List.replicate (i+2) false))) (.cells true) true = some r at offered
          cases h : classify (t (List.replicate (i+2) false)) <;> simp [outcome,h,nextReply] at offered ⊢
          exact offered.symm
    have lt : i < n+2 := by
      apply Classical.byContradiction
      intro nge
      have eq : i = n+2 := by omega
      subst i
      change outcome (classify (t (List.replicate (n+2) false))) (.cells true) true = some r at offered
      cases h : classify (t (List.replicate (n+2) false)) <;> simp_all [outcome]
    exact ⟨by omega,token ▸ next_position classify true i⟩
  · exact ⟨0,.inr fun i _ => position_even classify true i⟩

theorem endless_scan
    (cells : ∀ i, classify (t (List.replicate (i+2) false)) = .cell) :
    Nonempty ((arena classify).Plan t 0) := by
  let v := position classify false
  refine (arena classify).linear (fun _ => True) v (fun _ => false) rfl trivial ?_ ?_ ?_
  · intro i _
    refine ⟨by rw [show v i = position classify false i from rfl,position_bill]; simp,?_⟩
    cases i with
    | zero =>
      change admissible (classify (t [])) .start = true
      cases classify (t []) <;> rfl
    | succ i =>
      cases i with
      | zero =>
        change admissible (classify (t [false])) (.row _) = true
        cases classify (t [false]) <;> rfl
      | succ i =>
        change admissible (classify (t (List.replicate (i+2) false))) (.cells false) = true
        rw [cells]
        rfl
  · intro i r _ offer
    have offered := of_decide_eq_true offer
    have token : r = nextReply classify false i := by
      cases i with
      | zero => cases h : classify (t []) <;> simp [v,position,outcome,h,nextReply] at offered ⊢; exact offered.symm
      | succ i =>
        cases i with
        | zero => cases h : classify (t [false]) <;> simp [v,position,outcome,h,nextReply] at offered ⊢; exact offered.symm
        | succ i =>
          change outcome (classify (t (List.replicate (i+2) false))) (.cells false) false = some r at offered
          rw [cells] at offered
          exact (Option.some.inj offered).symm
    exact ⟨trivial,token ▸ next_position classify false i⟩
  · exact ⟨0,.inr fun i _ => position_even classify false i⟩

theorem finite : ∃ n, Nonempty ((arena classify).Plan t n) := by
  by_cases actual : ∃ n, classify (t (List.replicate (n+2) false)) ≠ .cell
  · obtain ⟨n,h⟩ := actual
    exact ⟨n,length_scan classify t h⟩
  · exact ⟨0,endless_scan classify t (fun i =>
      Classical.byContradiction (fun h => actual ⟨i,h⟩))⟩

theorem scan_lower {n b : Nat} (root : classify (t []) = .start)
    (row : classify (t [false]) = .row)
    (cells : ∀ i < n, classify (t (List.replicate (i+2) false)) = .cell)
    (ends : classify (t (List.replicate (n+2) false)) = .finish)
    (P : (arena classify).Plan t b) : n ≤ b := by
  let pay : Bool := P.play P.init
  have first : (arena classify).offered (t (P.pos P.init).1.1) (P.pos P.init).1.2
      (P.play P.init) (nextReply classify pay 0) = true := by
    rw [P.start]
    change decide (outcome (classify (t [])) .start pay = some (nextReply classify pay 0)) = true
    rw [root]
    exact decide_eq_true rfl
  let init := P.update P.init (nextReply classify pay 0)
  have init_at : P.pos init = position classify pay 1 := by
    change P.pos (P.update P.init _) = _
    rw [P.step _ _ first,P.start]
    simpa [position] using (next_position classify pay 0).symm
  obtain ⟨x,atEnd⟩ := Arena.Plan.follow (arena classify) P
    (fun i => position classify pay (i+1)) (fun i => nextReply classify pay (i+1)) init_at
    (n := n+1) (fun i _ => next_position classify pay (i+1)) (fun i hi m _ => by
      cases i with
      | zero =>
        change decide (outcome (classify (t [false])) (.row pay) m = some _) = true
        rw [row]
        exact decide_eq_true rfl
      | succ i =>
        change decide (outcome (classify (t (List.replicate (i+2) false))) (.cells pay) m = some _) = true
        rw [cells _ (by omega)]
        exact decide_eq_true rfl)
  have legal := P.legal x
  rw [atEnd] at legal
  have charge := legal.1
  change (position classify pay (n+2)).2 / 2 ≤ b at charge
  rw [position_bill] at charge
  have atFinish := legal.2
  change admissible (classify (t (List.replicate (n+2) false))) (.cells pay) = true at atFinish
  rw [ends] at atFinish
  cases eq : pay
  · simp [eq,admissible] at atFinish
  · simpa [eq] using charge

end Cost.Projection.Fallback
