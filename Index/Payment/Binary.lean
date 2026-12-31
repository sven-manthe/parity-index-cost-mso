import Index.Payment.Upper
import Index.CostMachines

/-! Full binary tree arenas with one counter. The counterexample uses
two slots, two choices per vertex and a finite generator.
A public address lists directions newest first. Each slot has a
nonempty menu indexed by I. Repeating an edge is allowed.
The generator state is determined by the address alone. -/
namespace Index.Payment.Binary
inductive Action where | skip | inc | reset

structure Arc (S : Type) where
  dir : Bool
  dest : S
  op : Action

structure Arena (Q S I : Type) where
  slot : S
  root : Q
  child : Q → Bool → Q
  eve : Q → S → Bool
  bad : Q → S → Bool
  menu : Q → S → I → Arc S

abbrev Address := List Bool

structure Policy (Q M S I : Type) where
  init : M
  choose : Address → Q → S → M → I
  update : Address → Q → S → M → Arc S → M

structure Position (Q M S : Type) where
  addr : Address
  gen : Q
  slot : S
  mem : M
  charge : Nat

variable {Q M S I : Type} (G : Arena Q S I) (T : Policy Q M S I)

def start : Position Q M S := ⟨[],G.root,G.slot,T.init,0⟩

def action (q : Nat) : Action → Nat
  | .skip => q
  | .inc => q+1
  | .reset => 0

def play (x : Position Q M S) (b : I) : Position Q M S :=
  let i := if G.eve x.gen x.slot then T.choose x.addr x.gen x.slot x.mem else b
  let e := G.menu x.gen x.slot i
  let q := action x.charge e.op
  ⟨e.dir :: x.addr,G.child x.gen e.dir,e.dest,T.update x.addr x.gen x.slot x.mem e,q⟩

def color (x : Position Q M S) := G.bad x.gen x.slot

/-- Each edge contributes its destination color. -/
inductive Walk : Position Q M S → Position Q M S → Bool → Prop
  | nil (x) : Walk x x false
  | snoc {x y m} (path : Walk x y m) (b : I) :
      Walk x (play G T y b) (m || color G (play G T y b))

def Reached (x : Position Q M S) := ∃ m, Walk G T (start G T) x m

/-- The infinite losing play is given by consecutive finite blocks,
each visiting a bad vertex. The initial finite prefix can be empty. -/
def Wins (P : Nat) :=
  (∀ x, Reached G T x → x.charge ≤ P) ∧
  ¬ ∃ z : Nat → Position Q M S, Reached G T (z 0) ∧ ∀ i, Walk G T (z i) (z (i+1)) true

variable {G T} {x y z : Position Q M S} {m n : Bool}
theorem Walk.append (a : Walk G T x y m) (b : Walk G T y z n) :
    Walk G T x z (m || n) := by
  induction b with
  | nil => simpa
  | snoc _ i ih => rw [← Bool.or_assoc]; exact .snoc ih i

theorem Reached.extend (r : Reached G T x) (w : Walk G T x y m) : Reached G T y :=
  r.elim fun _ h => ⟨_,h.append w⟩

theorem Reached.public (r : Reached G T x) :
    x.gen = x.addr.foldr (fun b q => G.child q b) G.root := by
  obtain ⟨_,w⟩ := r
  generalize he : start G T = a at w
  induction w with
  | nil => subst a; rfl
  | snoc _ b ih =>
    simp only [play,List.foldr_cons]
    rw [ih]

abbrev Board (Q : Type) := Arena Q Bool Bool
abbrev Strategy (Q M : Type) := Policy Q M Bool Bool
abbrev Node (Q M : Type) := Position Q M Bool

variable {N K : Nat}
inductive Stage (N : Nat) where
  | offer (i : Fin N)
  | ask (i : Fin N)
  | answer (i : Fin N)
  | mark | join | sink

abbrev State (N K : Nat) := Stage N × Register N K

def initial (h : 0 < N) : Stage N := .offer ⟨0,h⟩

def child (h : 0 < N) (s : State N K) (b : Bool) : State N K :=
  let r := s.2
  match s.1 with
  | .offer i => if b then (.ask i,r) else
      if ok : i.val+1 < N then (.offer ⟨i.val+1,ok⟩,r) else (.sink,r)
  | .ask i => (.answer i,r)
  | .answer i => match r.step i b with
    | some t => (.mark,t)
    | none => (.sink,r)
  | .mark => (.join,r)
  | .join => (initial h,r)
  | .sink => (.sink,r)

def board (h : 0 < N) (K : Nat) : Board (State N K) where
  slot := false
  root := (initial h,Register.value [])
  child := child h
  eve s _ := match s.1 with | .ask _ => true | _ => false
  bad s slot := match s.1 with | .join => slot | _ => false
  menu s slot b := match s.1 with
    | .offer i => ⟨b || decide (i.val+1 = N),false,.skip⟩
    | .ask _ => ⟨false,b,if b then .inc else .skip⟩
    | .answer _ => ⟨slot || b,false,.skip⟩
    | .mark => ⟨false,b,if b then .reset else .skip⟩
    | .join | .sink => ⟨false,false,.skip⟩

def stages (N : Nat) : Listing (Stage N) :=
  ⟨(List.finRange N).map .offer ++ (List.finRange N).map .ask ++
    (List.finRange N).map .answer ++ [.mark,.join,.sink], by intro x; cases x <;> simp⟩

def regular (N K : Nat) : Listing (State N K) :=
  (stages N).prod (show Listing (Register N K) from
    ⟨(Listing.arr N (.fin (N*K+1))).elems.map fun f i =>
      ⟨min (f i).val ((i.val+1)*K),Nat.lt_succ_of_le (Nat.min_le_right ..)⟩,by
      intro r
      let f : Fin N → Fin (N*K+1) := fun i =>
        ⟨(r i).val,Nat.lt_of_lt_of_le (r i).isLt (Nat.succ_le_succ (Nat.mul_le_mul_right _ i.isLt))⟩
      refine List.mem_map.mpr ⟨f,Listing.covers _ _,?_⟩
      exact funext fun i => Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ (r i).isLt))⟩)

end Index.Payment.Binary
