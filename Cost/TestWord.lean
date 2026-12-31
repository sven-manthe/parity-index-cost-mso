import Cost.Spoil
import Index.Sharp.Control

/-! A branch tester reading a row of the strategy table at each node.
The first active state checks its mark on the current letter. -/
namespace Cost.Multi.Game
open Index Index.Round Index.Factor
variable {l : Nat} (G : Game l)
abbrev Marks := Fin l → G.Q → Bool
abbrev Symbol := Fin l × G.Row × Bool

def rows : Listing G.Row := .arr _ (G.memories.func (.arr _ ((Listing.fin _).prod G.memories)))
def symbols : Listing G.Symbol := (Listing.fin _).prod (G.rows.prod .bool)

instance rowEq : DecidableEq G.Row :=
  letI : DecidableEq (G.U → G.D × G.Mem) := (Listing.fin _).decFunc
  letI : DecidableEq (G.Mem → G.U → G.D × G.Mem) := G.memories.decFunc
  (Listing.fin _).decFunc

inductive W where
  | seek
  | active (first : Bool) (q : G.Q) (m : G.Mem) (a : G.U)
  | done
deriving DecidableEq

def wordStates : Listing G.W :=
  let l := Listing.bool.prod ((Listing.fin G.states).prod (G.memories.prod (.fin G.actions)))
  ⟨.seek :: .done :: l.elems.map (fun x => .active x.1 x.2.1 x.2.2.1 x.2.2.2),by
    rintro (_|⟨b,q,m,a⟩|_)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(b,q,m,a),l.covers _,rfl⟩))
    · exact List.mem_cons_of_mem _ List.mem_cons_self⟩

variable {G}
def launch : G.W → Bool
  | .seek => true
  | .active b _ m _ => b && decide (m = G.initial)
  | .done => false

def land (q : G.Q) (m : G.Mem) : G.W → Bool
  | .active false r n _ => decide (q = r ∧ m = n)
  | _ => false

def allowed (mark : G.Marks) (w : G.W) (x : G.Symbol) (v : G.W) : Bool :=
  match w with
  | .seek => launch v
  | .done => decide (v = .done)
  | .active b q m a =>
    let dm := x.2.1 q m a
    (!b || mark x.1 q) && G.enabled x.1 q a &&
      (if G.offered x.1 q a dm.1 then
         decide (G.dir x.1 q a dm.1 = x.2.2) && land (G.target x.1 q a dm.1) dm.2 v
       else decide ((∀ d, G.offered x.1 q a d = false) ∧ v = .done))

def command (w : G.W) (x : G.Symbol) : Cost.Counter.Ops G.C :=
  match w with
  | .active _ q m a =>
    let d := (x.2.1 q m a).1
    if G.offered x.1 q a d then G.ops x.1 q a d else fun _ => .hold
  | _ => fun _ => .hold

def paint (w : G.W) (x : G.Symbol) : Nat :=
  match w with
  | .active _ q m a => (G.color x.1 q a (x.2.1 q m a).1).val
  | .seek => 1
  | .done => 0

def tester (mark : G.Marks) : BWord G.Symbol where
  Q := G.W
  C := G.C
  states := G.wordStates
  counters := .fin G.digits
  initial := launch
  legal := allowed mark
  priority := fun w x _ => paint w x
  action := fun w x _ => command w x

def letter (t : InputTree l) (T : G.Table) (u : List Bool) (d : Bool) : G.Symbol :=
  (t u,T u,d)
def input (t : InputTree l) (T : G.Table) (δ : Word.Ray) (i : Nat) :=
  letter t T (Odd.pref δ i) (δ i)

theorem lands {q : G.Q} {m : G.Mem} {w : G.W} :
    land (G := G) q m w = true ↔ ∃ a, w = .active false q m a := by
  cases w with
  | active b r n a => cases b <;> simp [land] <;> grind
  | seek | done => simp [land]

variable {t : InputTree l} {T : G.Table} {mark : G.Marks} {δ : Word.Ray}
  {q : G.Q} {m : G.Mem} {a : G.U} {b : Bool} {v : G.W} {i : Nat}

theorem allowed_active :
    allowed mark (.active b q m a) (input t T δ i) v = true ↔
    let u := Odd.pref δ i
    let dm := T u q m a
    (b = true → mark (t u) q = true) ∧ G.enabledAt t (u,q) a ∧
    ((G.offeredAt t (u,q) a dm.1 ∧ G.dir (t u) q a dm.1 = δ i ∧
      ∃ a', v = .active false (G.target (t u) q a dm.1) dm.2 a') ∨
     ((¬∃ d, G.offeredAt t (u,q) a d) ∧ v = .done)) := by
  simp only [allowed,input,letter,enabledAt,offeredAt,Bool.and_eq_true]
  by_cases h : G.offered (t (Odd.pref δ i)) q a (T (Odd.pref δ i) q m a).1 = true
  next =>
    have ex : ∃ d, G.offered (t (Odd.pref δ i)) q a d = true := ⟨_,h⟩
    cases b <;> simp [h,ex,lands,and_assoc] <;> grind
  next =>
    cases b <;> simp [h,and_assoc] <;> grind

end Cost.Multi.Game
