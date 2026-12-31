import Cost.MachineTape

/-! A bounded simulation of arbitrary Pilot programs with a variable
number of tapes. The natural codes can be evaluated by a single
Pilot program using bounded iterations. -/
namespace Cost.Machine.Sim
open Pilot

def opcode : Pilot.Op → Nat
  | .left i => pair 0 (pair i 0)
  | .mark i => pair 1 (pair i 0)
  | .pop i => pair 2 (pair i 0)
  | .onBlank i d => pair 3 (pair i d)
  | .goto d => pair 4 (pair 0 d)

def program (p : List Pilot.Op) := pack (p.map opcode)

def rowCode (m : Nat) (f : Nat → Nat) := pack ((List.range m).map f)

theorem read_row {i m : Nat} (lt : i < m) (f : Nat → Nat) :
    priority (rowCode m f) i = f i := by
  rw [rowCode,priority_eq _ _ (by simpa using lt),List.getElem_map,List.getElem_range]

theorem fetch {i : Nat} {p : List Pilot.Op} (lt : i < p.length) :
    priority (program p) i = opcode p[i] := by
  rw [program,priority_eq _ _ (by simpa using lt),List.getElem_map]

def update (o i a : Nat) :=
  if i = head (tail o) then
    if head o = 0 then leftCode a
    else if head o = 1 then markCode a
    else if head o = 2 then popCode a
    else a
  else a

def jump (m pc o b : Nat) :=
  if head o = 3 then
    if head (tail o) < m then
      if bit (head (priority b (head (tail o)))) then pc+1 else tail (tail o)
    else tail (tail o)
  else if head o = 4 then tail (tail o)
  else pc+1

def applyCode (m pc o b : Nat) :=
  pair (jump m pc o b) (rowCode m fun i => update o i (priority b i))

def tick (m prog z : Nat) :=
  if head z < len prog then
    applyCode m (head z) (priority prog (head z)) (tail z)
  else z

variable {m : Nat}

def Implements (z : Nat) (c : Nat × Bank m) :=
  head z = c.1 ∧ ∀ i : Fin m, Holds (priority (tail z) i.val) (c.2 i)

theorem apply_correct {pc b : Nat} {t : Bank m}
    (h : ∀ i : Fin m, Holds (priority b i.val) (t i)) (o : Pilot.Op) :
    Implements (applyCode m pc (opcode o) b) (o.act pc t) := by
  unfold Implements applyCode
  rw [head_pair,tail_pair]
  constructor
  · cases o with
    | onBlank i d =>
      by_cases lt : i < m
      · simp [opcode,jump,Pilot.Op.act,lt,(h ⟨i,lt⟩).read]
      · simp [opcode,jump,Pilot.Op.act,lt]
    | _ => simp [opcode,jump,Pilot.Op.act]
  · intro i
    rw [read_row i.isLt]
    cases o with
    | left j =>
      by_cases eq : i.val = j
      · simpa [update,opcode,Pilot.Op.act,change,eq] using (h i).left
      · simpa [update,opcode,Pilot.Op.act,change,eq] using h i
    | mark j =>
      by_cases eq : i.val = j
      · simpa [update,opcode,Pilot.Op.act,change,eq] using (h i).mark
      · simpa [update,opcode,Pilot.Op.act,change,eq] using h i
    | pop j =>
      by_cases eq : i.val = j
      · simpa [update,opcode,Pilot.Op.act,change,eq] using (h i).pop
      · simpa [update,opcode,Pilot.Op.act,change,eq] using h i
    | onBlank j d => simpa [update,opcode,Pilot.Op.act] using h i
    | goto d => simpa [update,opcode,Pilot.Op.act] using h i

def advance (p : List Pilot.Op) (c : Nat × Bank m) := (step p c).getD c

theorem tick_correct {z : Nat} {c : Nat × Bank m}
    (h : Implements z c) (p : List Pilot.Op) :
    Implements (tick m (program p) z) (advance p c) := by
  have length : len (program p) = p.length := by simp [program,len_ok]
  rw [tick,length,h.1]
  by_cases lt : c.1 < p.length
  · rw [ite_eq_left lt,fetch lt,advance,step,List.getElem?_eq_getElem lt]
    exact apply_correct h.2 _
  · rw [ite_eq_right lt,advance,step,List.getElem?_eq_none (by omega)]
    exact h

/-- The simulated input program sees (y,j,s) on tapes 0,1,2.
Acceptance is a halt with a marked head on output tape 3. -/
def arguments (y j s : Nat) : Store :=
  fun i => if i = 0 then y else if i = 1 then j else if i = 2 then s else 0

def beginCode (m y j s : Nat) :=
  pair 0 (rowCode m fun i => unaryCode (arguments y j s i))

def beginAt (m y j s : Nat) := (0,encode m (arguments y j s))

theorem begin_correct (m y j s : Nat) :
    Implements (beginCode m y j s) (beginAt m y j s) := by
  refine ⟨head_pair ..,fun i => ?_⟩
  rw [beginCode,tail_pair,read_row i.isLt]
  exact unary_holds _

def iterate (f : α → α) (a : α) : Nat → α
  | 0 => a
  | n+1 => f (iterate f a n)

theorem iterate_correct {z : Nat} {c : Nat × Bank m}
    (h : Implements z c) (p : List Pilot.Op) (n : Nat) :
    Implements (iterate (tick m (program p)) z n) (iterate (advance p) c n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact tick_correct ih p

def yes (prog z : Nat) :=
  decide (len prog ≤ head z) && bit (head (priority (tail z) 3))

theorem yes_iff {z : Nat} {c : Nat × Bank m}
    (h : Implements z c) (p : List Pilot.Op) (hm : 3 < m) :
    yes (program p) z = true ↔ step p c = none ∧ c.2 ⟨3,hm⟩ 0 = true := by
  rw [yes,h.1,Bool.and_eq_true,decide_eq_true_eq,(h.2 ⟨3,hm⟩).read]
  simp [program,len_ok,step]

def Accept (p : List Pilot.Op) (m : Nat) (hm : 3 < m) (y j s : Nat) :=
  ∃ c, Reaches p (beginAt m y j s) c ∧ step p c = none ∧ c.2 ⟨3,hm⟩ 0 = true

theorem iterate_reaches (p : List Pilot.Op) (c : Nat × Bank m) (n : Nat) :
    Reaches p c (iterate (advance p) c n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [iterate]
    apply ih.trans
    unfold advance
    cases h : step p _ with
    | none => exact .refl
    | some z => exact .cons h .refl

theorem iterate_succ (f : α → α) (a : α) (n : Nat) :
    iterate f a (n+1) = iterate f (f a) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem reaches_iterate {p : List Pilot.Op} {c d : Nat × Bank m}
    (reach : Reaches p c d) (stop : step p d = none) :
    ∃ n, ∀ t ≥ n, iterate (advance p) c t = d := by
  induction reach with
  | refl =>
    refine ⟨0,fun t _ => ?_⟩
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate,ih (Nat.zero_le _),advance,stop]; rfl
  | cons stepEq _ ih =>
    obtain ⟨n,h⟩ := ih stop
    refine ⟨n+1,fun t ht => ?_⟩
    cases t with
    | zero => omega
    | succ t =>
      rw [iterate_succ,show advance p _ = _ from
        (by rw [advance,stepEq])]
      exact h t (by omega)

end Cost.Machine.Sim
