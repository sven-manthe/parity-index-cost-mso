import Cost.Multi

/-! The forest for one defense. Each selected object records an actual
finite history. Selection uses arbitrary batches, but only selected
parents have their continuations considered at the next level. -/
namespace Cost.Multi.Game
open Index Index.Round Index.Selection Cost.Counter
open Classical
noncomputable section

variable {l : Nat} (G : Game l)

inductive Occ where
  | seed : G.P → Occ
  | extend : Occ → G.U → Occ

variable {G} {t : InputTree l} {K : Nat}
def parent : G.Occ → Option G.Occ
  | .seed _ => none
  | .extend x _ => some x

variable (D : G.Defense t K)
def cfg : G.Occ → G.Config
  | .seed p => G.start p G.raw₀
  | .extend x a => advance t (G.compressed K) (cfg x) a (D.reply (cfg x) a)

def keyOrder (o : G.Order) := (orders (List.finRange G.digits)).elems.idxOf o

theorem keyOrder_lt (o : G.Order) : keyOrder (G := G) o < factorial G.digits := by
  have h := List.idxOf_lt_length_of_mem ((orders (List.finRange G.digits)).covers o)
  simpa only [keyOrder,orders_length,List.length_finRange] using h

theorem keyOrder_inj {x y : G.Order} (eq : keyOrder (G := G) x = keyOrder (G := G) y) : x = y := by
  let a := orders (List.finRange G.digits)
  have read (o : G.Order) := List.getElem_idxOf (List.idxOf_lt_length_of_mem (a.covers o))
  change a.elems.idxOf x = a.elems.idxOf y at eq
  rw [← read x, ← read y]
  congr 1

def state (x : G.Occ) := key (factorial G.digits) (cfg D x).1.2.val
  (keyOrder (G := G) (cfg D x).2.2.1)

theorem state_lt (x : G.Occ) : state D x < G.total := by
  simpa [state,key,total] using key_lt (s := 0)
    (keyOrder_lt (G := G) (cfg D x).2.2.1) (cfg D x).1.2.isLt

theorem same_state {x y : G.Occ} (eq : state D x = state D y) :
    (cfg D x).1.2 = (cfg D y).1.2 ∧ (cfg D x).2.2.1 = (cfg D y).2.2.1 := by
  obtain ⟨a,b⟩ := (key_eq (keyOrder_lt (G := G) (cfg D x).2.2.1)
    (keyOrder_lt (G := G) (cfg D y).2.2.1)).mp eq
  exact ⟨Fin.ext a,keyOrder_inj (G := G) b⟩

abbrev raw (x : G.Occ) := (cfg D x).2.2.2

def arena (h : Nat) : Arena G.Occ where
  state := state D
  raw := raw D
  R := Nat
  base := 0
  stamp := raw D
  lt := Nat.lt
  wf := Nat.lt_wfRel.wf
  trans := Nat.lt_trans
  total x y := by
    rcases Nat.lt_trichotomy (raw D x) (raw D y) with l | e | g
    · exact .inr (.inl l)
    · exact .inl e
    · exact .inr (.inr g)
  same := id
  parent := parent
  K := K
  d := G.digits
  h := h

def data (h : Nat) : Routing.Data G.Occ where
  num := arena D h
  pr := fun x => priority (cfg D x)
  rank := fun c => Routing.rankArena (edge D) priority (2*c) (cfg D)

abbrev Addr := List Bool

structure Eligible (a : Addr) (x : G.Occ) : Prop where
  place : (cfg D x).1.1 = a
  lose : G.Lost t K (cfg D x)
  safe : raw D x < K^G.digits
  source : ∀ y, parent x = some y → edge D (cfg D y) (cfg D x)

theorem Eligible.legal {D : G.Defense t K} {a : Addr} {x : G.Occ} (h : Eligible D a x)
    (b : Nat) : (data D b).Legal G.levels x := by
  intro c _ y par le
  exact Routing.rank_step (edge D) priority (2*c) (cfg D) (reject D) (by omega)
    (h.source _ par) le

def batch (a : Addr) (p : Pool G.Occ) : Batch G.Occ :=
  fun y => Eligible D a y ∧ ∀ x, parent y = some x → p x > 0

theorem finite_batch (a : Addr) (p : Pool G.Occ)
    (finite : Arena.covered (fun x => p x > 0)) : Arena.covered (batch D a p) := by
  obtain ⟨xs,mem⟩ := finite
  refine ⟨(List.finRange G.states).map (fun q => Occ.seed (a,q)) ++
    xs.flatMap (fun x => (List.finRange G.actions).map (Occ.extend x)),?_⟩
  rintro (⟨⟨u,q⟩⟩|⟨x,m⟩) h
  · have eq : u = a := h.1.place
    subst u
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,mem _ (h.2 _ rfl),
      List.mem_map.mpr ⟨m,List.mem_finRange _,rfl⟩⟩)


variable (G)
def slots := Routing.slots G.total G.levels
def margin (h : Nat) := Routing.margin G.total G.levels h
def base (h : Nat) := 2*G.margin h + h + 2
def cost (h : Nat) := G.correction (G.base h)

variable {G}
structure Layout (h : Nat) where
  machine : Machine G.Occ
  valid : (arena D h).Valid G.total G.slots (G.margin h) machine
  handles : (data D h).Handles machine G.total G.levels (G.margin h)

def layout (h : Nat) : Layout D h :=
  let e := (data D h).selector G.total G.levels
  ⟨e.choose,e.choose_spec.1,e.choose_spec.2⟩

namespace Layout
variable {D : G.Defense t K} {h : Nat} (L : Layout D h)

def beforeRev : Addr → Pool G.Occ
  | [] => fun _ => 0
  | _::s => (L.machine (beforeRev s) (batch D s.reverse (beforeRev s))).pool

def prev (a : Addr) := L.beforeRev a.reverse
def inputs (a : Addr) := batch D a (L.prev a)
def plan (a : Addr) := L.machine (L.prev a) (L.inputs a)
def pool (a : Addr) := (L.plan a).pool
def go (a : Addr) := (L.plan a).go

theorem prev_child (a : Addr) (d : Bool) : L.prev (a++[d]) = L.pool a := by
  simp [prev,List.reverse_append,beforeRev,pool,plan,inputs]

theorem width (a : Addr) : (arena D h).width (L.inputs a) G.total :=
  ⟨List.range G.total,by simp,fun x _ => List.mem_range.mpr (state_lt D x)⟩

theorem good (a : Addr) : (arena D h).Good (L.inputs a) G.slots (G.margin h) (L.plan a) :=
  L.valid _ _ (L.width a)

theorem covered (a : Addr) : Arena.covered (L.inputs a) := by
  apply finite_batch
  unfold prev
  generalize a.reverse = s
  induction s with
  | nil => exact ⟨[],fun _ hx => (Nat.lt_irrefl 0 hx).elim⟩
  | cons d s ih =>
    have H := finite_batch D s.reverse _ ih
    apply H.sub
    intro x hx
    have eq : L.prev s.reverse = L.beforeRev s := by simp [prev]
    have sel := (L.good s.reverse).selected
    unfold plan inputs at sel
    rw [eq] at sel
    exact sel x hx

theorem eligible {x : G.Occ} {a : Addr} (hx : L.pool a x > 0) : Eligible D a x :=
  ((L.good a).selected _ hx).1

theorem routed {y : G.Occ} {p : G.P} (hy : L.inputs p.1 y) (atY : (cfg D y).1 = p) :
    let x := L.go p.1 y
    L.pool p.1 x > 0 ∧ (cfg D x).1 = p ∧ (cfg D x).2.2.1 = (cfg D y).2.2.1 ∧
      Routes K (G.margin h) G.digits (raw D y) (raw D x) := by
  have g := L.good p.1
  have hx := g.live _ hy
  obtain ⟨eq,ord⟩ := same_state D (x := L.go p.1 y) (y := y) (g.state y hy)
  exact ⟨hx,Prod.ext (L.eligible hx).place (eq.trans (congrArg Prod.snd atY)),ord,g.compare y hy⟩

end Layout
end
end Cost.Multi.Game
