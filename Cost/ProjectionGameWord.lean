import Cost.ProjectionBuchi
import Cost.Table

namespace Cost.Projection.GameWord
open Index Index.Round Index.Sharp Index.Factor
variable (G : Cost.Game)

abbrev Row := Fin G.states → G.Move → G.Reply
abbrev Symbol := Fin G.letters × Row G × Bool
abbrev State := Option (Fin G.states) × Cost.Op

def opList : Listing Cost.Op := ⟨[.skip,.pay,.reset],by intro op; cases op <;> simp⟩
def rows : Listing (Row G) := .arr G.states (.arr G.moves (.fin _))
def alphabet : Listing (Symbol G) := (Listing.fin G.letters).prod ((rows G).prod .bool)
def states : Listing (State G) := (Listing.option (Listing.fin G.states)).prod opList

instance : DecidableEq (Row G) :=
  letI : DecidableEq (G.Move → G.Reply) := (Listing.fin _).decFunc
  (Listing.fin _).decFunc

def idle : State G := (none,.skip)
def active (a : Fin G.states) (o : Cost.Op) : State G := (some a,o)

def counter : Cost.Op → BOp
  | .skip => .hold
  | .pay => .incrementCheck
  | .reset => .clear

@[simp] theorem counter_hold_iff {o : Cost.Op} : counter o = .hold ↔ o = .skip := by
  cases o <;> decide

theorem counter_act (o : Cost.Op) (z : Nat) : (counter o).apply z = o.act z := by
  cases o <;> rfl

def chosen (x : Symbol G) (a : Fin G.states) (m : G.Move) := x.2.1 a m
def edge (x : Symbol G) (a : Fin G.states) (m : G.Move) :=
  G.edge x.1 a m (chosen G x a m)

def replyExists (x : Symbol G) (a : Fin G.states) (m : G.Move) : Bool :=
  B.test _ (.fin _) (fun r => G.offered x.1 a m r)

def step (q : State G) (x : Symbol G) (q' : State G) : Bool :=
  match q.1 with
  | none => decide (q' = idle G)
  | some a => B.test _ (.fin _) (fun m =>
    G.enabled x.1 a m &&
    ((G.offered x.1 a m (chosen G x a m) &&
      decide ((edge G x a m).1 = x.2.2 ∧ q' = active G (edge G x a m).2.1 (edge G x a m).2.2)) ||
     (!replyExists G x a m && decide (q' = idle G))))

def LiveEdge (x : Symbol G) (a : Fin G.states) (m : G.Move) (q' : State G) :=
  G.offered x.1 a m (chosen G x a m) = true ∧
  (edge G x a m).1 = x.2.2 ∧ q' = active G (edge G x a m).2.1 (edge G x a m).2.2

def Stops (x : Symbol G) (a : Fin G.states) (m : G.Move) :=
  ¬∃ r, G.offered x.1 a m r = true

@[simp] theorem step_idle (q' : State G) (x : Symbol G) :
    step G (idle G) x q' = true ↔ q' = idle G := by exact decide_eq_true_iff

@[simp] theorem step_active (a : Fin G.states) (o : Cost.Op) (q' : State G) (x : Symbol G) :
    step G (active G a o) x q' = true ↔
      ∃ m, G.enabled x.1 a m = true ∧
        (LiveEdge G x a m q' ∨ (Stops G x a m ∧ q' = idle G)) := by
  simp only [step,active,B.test,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,
    Listing.fin,List.mem_finRange,true_and,LiveEdge,Stops,replyExists,
    Bool.not_eq_true',List.any_eq_false]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  apply or_congr
  · exact and_congr_right (fun _ => decide_eq_true_iff)
  · simp only [true_implies,not_exists]
    apply and_congr_right
    intro _
    exact decide_eq_true_iff

def machine (root : Fin G.states) : BWord (Symbol G) where
  Q := State G
  C := Unit
  states := states G
  counters := ⟨[()],by simp⟩
  initial q := decide (q = active G root .skip)
  legal := step G
  priority _ _ q := if q.2 = .reset then 1 else 0
  action _ _ q _ := counter q.2

abbrev table (root : Fin G.states) := (machine G root).tabulate (alphabet G)

abbrev letterAt (t : G.Tree) (T : G.Table) (r : List Bool) (d : Bool) : Symbol G :=
  (t r,(fun a m => T.reply (r,a) m),d)

def input (t : G.Tree) (T : G.Table) (δ : Nat → Bool) : Nat → Symbol G :=
  fun i => letterAt G t T (Odd.pref δ i) (δ i)

def Quiet (root : Fin G.states) (s : Nat → Symbol G) (b : Nat) :=
  ∃ q : Nat → State G, q 0 = active G root .skip ∧
    (∀ i, step G (q i) (s i) (q (i+1)) = true) ∧
    (∀ i, bCount (fun j => counter (q (j+1)).2) i ≤ b) ∧
    Eventually (fun i => (q (i+1)).2 = .skip)

theorem table_zero (root : Fin G.states) :
    ∀ a x b, Skip (table G root) a x b → (table G root).priority a x b = 0 := by
  intro a x b h
  have hold := h.2 (0 : Fin 1)
  change counter ((states G).read b).2 = .hold at hold
  simp only [counter_hold_iff] at hold
  change (if ((states G).read b).2 = Cost.Op.reset then 1 else 0) = 0
  simp [hold]

theorem quiet_tabulate (root : Fin G.states) (s : Nat → Symbol G) (b : Nat) :
    QuietLow (table G root) (fun i => (alphabet G).code (s i)) b ↔ Quiet G root s b := by
  let enc := (alphabet G).code
  let word := table G root
  have encode (i : Nat) : (alphabet G).read (enc (s i)) = s i := Listing.read_code _ _
  constructor
  · rintro ⟨q,init,legal,cap,n,quiet⟩
    let r i := (states G).read (q i)
    refine ⟨r,?_,?_,?_,n,?_⟩
    · exact of_decide_eq_true init
    · intro i
      have h := legal i
      change step G (r i) ((alphabet G).read (enc (s i))) (r (i+1)) = true at h
      simpa only [encode] using h
    · exact cap (0 : Fin 1)
    · intro i hi
      exact counter_hold_iff.mp ((quiet i hi).2 (0 : Fin 1))
  · rintro ⟨q,init,legal,cap,n,quiet⟩
    obtain ⟨r,rep⟩ := Classical.axiomOfChoice (fun i => (states G).onto (q i))
    have same : ∀ i, (states G).read (r i) = q i := fun i => rep i
    refine ⟨r,?_,?_,?_,n,?_⟩
    · change decide ((states G).read (r 0) = active G root .skip) = true
      simp [same,init]
    · intro i
      change step G ((states G).read (r i)) ((alphabet G).read (enc (s i)))
        ((states G).read (r (i+1))) = true
      simpa only [same,encode] using legal i
    · intro c i
      change bCount (fun j => counter ((states G).read (r (j+1))).2) i ≤ b
      simpa only [same] using cap i
    · intro i hi
      refine ⟨?_,fun c => ?_⟩
      · change step G ((states G).read (r i)) ((alphabet G).read (enc (s i)))
          ((states G).read (r (i+1))) = true
        simpa only [same,encode] using legal i
      · change counter ((states G).read (r (i+1))).2 = .hold
        simpa only [same,counter_hold_iff] using quiet i hi

end Cost.Projection.GameWord
