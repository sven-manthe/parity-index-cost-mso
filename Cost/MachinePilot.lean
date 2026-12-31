import Cost.MachineBounds
import Pilot

/-! Column representation and the local step test of Section 11 for
the finite programs of Pilot. Tapes are indexed relative to their heads.
The first two carry unary inputs, with any further tapes blank.
Execution is prolonged at a missing instruction only for the total
function used in System.run. Such a bottom cannot pass a row test. -/
namespace Cost.Machine.TM
open Pilot

variable (p : List Pilot.Op) (m : Nat)

abbrev Control := Fin (bound p + 1)
abbrev Config := Control p × Bank (m+2)
abbrev Bits := Fin (m+2) → Bool × Bool
abbrev Letter := Control p × Bits m

def alphabet : Index.Listing (Letter p m) :=
  (Index.Listing.fin _).prod (Index.Listing.arr _ (Index.Listing.bool.prod Index.Listing.bool))

def start (x j : Nat) : Config p m :=
  (⟨0,by omega⟩,encode (m+2) (fun i => if i = 0 then x else if i = 1 then j else 0))

def raw (c : Config p m) : Nat × Bank (m+2) := (c.1.val,c.2)

def next (c : Config p m) : Config p m :=
  let z := (step p (raw p m c)).getD (raw p m c)
  (⟨min z.1 (bound p),by omega⟩,z.2)

theorem raw_next (c : Config p m) :
    raw p m (next p m c) = (step p (raw p m c)).getD (raw p m c) := by
  simp only [next,raw]
  generalize he : step p (c.1.val,c.2) = z
  cases z with
  | none => exact Prod.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.1.isLt)) rfl
  | some z => exact Prod.ext (Nat.min_eq_left (bounded_pc he)) rfl

def column (c : Config p m) (h : Nat) : Letter p m :=
  (c.1,fun i => (c.2 i h,c.2 i (-1-h)))

def active (a : Letter p m) := p[a.1.val]?.isSome

/-- Only head symbols can affect the next control. -/
def nextPC (head : Letter p m) : Nat :=
  let z : Nat × Bank (m+2) := (head.1.val,fun i _ => (head.2 i).1)
  ((step p z).getD z).1

theorem pc_correct (c : Config p m) :
    (next p m c).1.val = nextPC p m (column p m c 0) := by
  change (raw p m (next p m c)).1 = _
  rw [raw_next]
  unfold nextPC
  simp only [step,raw,column,Int.natCast_zero]
  cases p[c.1.val]? with
  | none => rfl
  | some o =>
    cases o <;> simp only [Option.map_some,Option.getD_some,Pilot.Op.act]

/-- At h=0, moving left uses the old symbol at -1 and popping
clears the symbol now at -1. At all larger h the predecessor
column supplies the nearer of the two new symbols. -/
def forecast (head : Letter p m) (prev : Option (Bits m)) (cur after : Bits m) : Bits m :=
  fun i =>
    match p[head.1.val]? with
    | some (.left a) =>
      if i.val = a then ((prev.map (fun v => (v i).1)).getD (cur i).2, (after i).2)
      else cur i
    | some (.mark a) =>
      if i.val = a then (if prev.isNone then true else (cur i).1, (cur i).2)
      else cur i
    | some (.pop a) =>
      if i.val = a then
        if (head.2 i).1 then ((after i).1,(prev.map (fun v => (v i).2)).getD false)
        else cur i
      else cur i
    | _ => cur i

def before (u : Nat → Letter p m) : Nat → Option (Bits m)
  | 0 => none
  | h+1 => some (u h).2

theorem forecast_correct (c : Config p m) (h : Nat) :
    (column p m (next p m c) h).2 =
    forecast p m (column p m c 0) (before p m (column p m c) h)
      (column p m c h).2 (column p m c (h+1)).2 := by
  have newTape := congrArg Prod.snd (raw_next p m c)
  simp only [raw,step] at newTape
  funext i
  simp only [column, newTape,forecast]
  cases p[c.1.val]? with
  | none => rfl
  | some op =>
    cases op with
    | left a =>
      by_cases eq : i.val = a
      · cases h <;> simp [Pilot.Op.act,change,eq,before,column] <;> congr 1 <;> omega
      · simp [Pilot.Op.act,change,eq]
    | mark a =>
      by_cases eq : i.val = a
      · cases h <;> simp [Pilot.Op.act,change,eq,before,column] <;> constructor <;> intro <;> omega
      · simp [Pilot.Op.act,change,eq]
    | pop a =>
      by_cases eq : i.val = a
      · cases h <;> by_cases onHead : c.2 i 0 = true <;> simp [Pilot.Op.act,change,eq,before,column,onHead]
        rename_i h
        simp [show (h : Int)+1 ≠ -1 by omega, show -1-((h : Int)+1) ≠ -1 by omega,
          show -1-((h : Int)+1)+1 = -1-h by omega]
      · simp [Pilot.Op.act,change,eq]
    | onBlank a b => simp [Pilot.Op.act]
    | goto a => rfl

/-- Control is checked on every column. The tape check on position h
is discharged upon seeing the next letter, hence is absent at L-1. -/
def test (L : Nat) (u v : Nat → Letter p m) :=
  1 ≤ L ∧ active p m (u 0) = true ∧
  (∀ h < L, (u h).1 = (u 0).1 ∧ (v h).1.val = nextPC p m (u 0)) ∧
  ∀ h, h + 1 < L → (v h).2 =
    forecast p m (u 0) (before p m u h) (u h).2 (u (h+1)).2

theorem passes (c : Config p m) (L : Nat) (act : active p m (column p m c 0) = true)
    (pos : 1 ≤ L) : test p m L (column p m c) (column p m (next p m c)) :=
  ⟨pos,act,fun _ _ => ⟨rfl,pc_correct p m c⟩,fun h _ => forecast_correct p m c h⟩

theorem shrink (L : Nat) (u v : Nat → Letter p m) (c : Config p m) (r : Nat)
    (ok : test p m L u v) (_act : active p m (column p m c 0) = true)
    (pos : 1 ≤ r) (le : r ≤ L) (agree : ∀ h < r, u h = column p m c h)
    (h : Nat) (hr : h+1 < r) : v h = column p m (next p m c) h := by
  apply Prod.ext
  · apply Fin.ext
    rw [(ok.2.2.1 h (by omega)).2,agree 0 pos]
    exact (pc_correct p m c).symm
  · have eq : before p m u h = before p m (column p m c) h := by
      cases h with
      | zero => rfl
      | succ h => simp only [before,agree h (by omega)]
    rw [ok.2.2.2 h (by omega),forecast_correct,agree 0 pos,eq,agree h (by omega),agree (h+1) hr]

def system : System (Letter p m) (Config p m) where
  init := start p m
  step := next p m
  col := column p m
  active := active p m
  first a := (a.2 ⟨0,by omega⟩).1
  second a := (a.2 ⟨1,by omega⟩).1
  init_first := by intros; simp [start,column,encode,unary]
  init_second := by intros; simp [start,column,encode,unary]
  test := test p m
  passes := passes p m
  shrink := shrink p m

theorem halted_iff (c : Config p m) :
    active p m (column p m c 0) = false ↔ step p (raw p m c) = none := by
  simp [active,column,step,raw]

theorem next_reaches (c : Config p m) : Reaches p (raw p m c) (raw p m (next p m c)) := by
  rw [raw_next]
  cases h : step p (raw p m c) with
  | none => exact .refl
  | some z => exact .cons h .refl

theorem run_reaches (x j t : Nat) :
    Reaches p (raw p m (start p m x j)) (raw p m ((system p m).run x j t)) := by
  induction t with
  | zero => exact .refl
  | succ t ih => exact ih.trans (next_reaches p m _)

/-- No termination hypothesis or bound on the visited tape interval
is needed. The functional iterate stops exactly on Pilot halting runs. -/
theorem halts_iff (x j : Nat) :
    Halts (system p m) x j ↔
      ∃ z, Reaches p (raw p m (start p m x j)) z ∧ step p z = none := by
  constructor
  · rintro ⟨_,s,_,stop⟩
    exact ⟨_,run_reaches p m x j s,(halted_iff p m _).mp stop⟩
  · rintro ⟨z,reach,stop⟩
    suffices h : ∀ a b, Reaches p a b → step p b = none →
        ∀ s, raw p m ((system p m).run x j s) = a → Halts (system p m) x j from
      h _ z reach stop 0 rfl
    intro a b r
    induction r with
    | refl =>
      intro done s eq
      refine ⟨s,s,Nat.le_refl _,(halted_iff p m _).mpr ?_⟩
      rw [eq,done]
    | cons h _ ih =>
      intro done s eq
      apply ih done (s+1)
      change raw p m (next p m ((system p m).run x j s)) = _
      rw [raw_next,eq,h]
      rfl

end Cost.Machine.TM
