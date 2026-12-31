import Cost.Replies

namespace Cost.Multi.Game
open Index Index.Round Cost.Counter

variable {l : Nat} (G : Game l)

structure Play where
  s : Nat → G.Side
  a : Nat → G.U

namespace Play
variable {G} (t : InputTree l) (T : G.Table) (r : G.Play)
def response (i : Nat) := (G.answer T (r.s i) (r.a i)).1
def op (i : Nat) := G.opAt t (r.s i).1 (r.a i) (r.response T i)
def color (i : Nat) := (G.prAt t (r.s i).1 (r.a i) (r.response T i)).val
def value (i : Nat) (c : G.C) := bCount (fun j => r.op t T j c) i

def Step (i : Nat) := G.enabledAt t (r.s i).1 (r.a i) ∧
  G.offeredAt t (r.s i).1 (r.a i) (r.response T i) ∧
  r.s (i+1) = G.after t T (r.s i) (r.a i)

def End (i : Nat) := G.enabledAt t (r.s i).1 (r.a i) ∧
  ¬∃ d, G.offeredAt t (r.s i).1 (r.a i) d

def Cheap (b : Nat) :=
  (∃ n, r.End t n ∧ (∀ i < n, r.Step t T i) ∧ ∀ i ≤ n, ∀ c, r.value t T i c ≤ b) ∨
  ((∀ i, r.Step t T i) ∧ MaxEven (r.color t T) ∧ ∀ i c, r.value t T i c ≤ b)

def order : Nat → G.Order
  | 0 => G.order₀
  | n+1 => Counter.next (order n) (r.op t T n)

def action (i : Nat) := emit (r.op t T i) (r.order t T i).val

theorem trace (n : Nat) :
    Counter.Trace G.digits (fun i => (r.order t T i).val) (r.value t T)
      (r.op t T) (r.action t T) n :=
  ⟨fun _ _ => G.order_length _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem fit (i : Nat) : Fits G.digits (r.action t T i) := by
  simpa only [action,G.order_length] using fits (r.op t T i) (r.order t T i).val

end Play

def Cheap (t : InputTree l) (T : G.Table) (p : G.P) (b : Nat) :=
  ∃ r : G.Play, r.s 0 = (p,G.initial) ∧ r.Cheap t T b

namespace Layout
noncomputable section
variable {G} {t : InputTree l} {K h : Nat} {D : G.Defense t K} (L : Layout D h)
  (r : G.Play)

abbrev x (i : Nat) := L.decode (r.s i)
abbrev y (i : Nat) := L.child (r.s i) (r.a i)
abbrev num (i : Nat) := raw D (L.x r i)

structure Ready (i : Nat) : Prop where
  aligned : L.Aligned (r.s i)
  order : (r.s i).2.1 = r.order t L.table i
  inner : Inner K (G.margin h) 0 G.digits (L.num r 0)
    (window (r.action t L.table) 0 i) (L.num r i)

variable {L r} {n : Nat}
theorem Ready.actual (hs : L.Ready r n) (step : r.Step t L.table n) :
    (cfg D (L.y r n)).2.2.1 = r.order t L.table (n+1) ∧
    raw D (L.y r n) = candidate K (r.action t L.table) (L.num r) n := by
  obtain ⟨_,_,ord,raw⟩ := hs.aligned.actual step.1
  rw [hs.order] at ord raw
  exact ⟨ord,raw⟩

theorem Ready.no_overflow (hs : L.Ready r n)
    (start : Routes K (G.margin h) G.digits 0 (L.num r 0))
    (room : G.margin h + h + G.margin h < K)
    (step : r.Step t L.table n) (cap : ∀ i ≤ n+1, ∀ c, r.value t L.table i c ≤ h) :
    raw D (L.y r n) < K^G.digits := by
  rw [(hs.actual step).2]
  have init : Routes K (G.margin h) (0+G.digits) 0 (L.num r 0) := by simpa using start
  apply routed_safe init _ ((r.trace t L.table (n+1)).safe cap) room
  rw [window_snoc (Nat.zero_le _)]
  exact .step _ hs.inner (r.fit t L.table n).1 (r.fit t L.table n).2 .refl

theorem Ready.more (hs : L.Ready r n) (step : r.Step t L.table n)
    (small : raw D (L.y r n) < K^G.digits) :
    L.inputs (r.s (n+1)).1.1 (L.y r n) ∧
    L.decode (r.s (n+1)) = L.go (r.s (n+1)).1.1 (L.y r n) ∧ L.Ready r (n+1) := by
  obtain ⟨ord,rawEq⟩ := hs.actual step
  have arr := hs.aligned.arrival step.1 small
  rw [← step.2.2] at arr
  obtain ⟨input,follow,aligned,nextOrd,route⟩ := arr
  refine ⟨input,follow,aligned,nextOrd.trans ord,?_⟩
  rw [window_snoc (Nat.zero_le _)]
  refine .step _ hs.inner (r.fit t L.table n).1 (r.fit t L.table n).2 ?_
  rw [Nat.zero_add]
  rw [rawEq] at route
  exact route


theorem ready (first : L.Aligned (r.s 0)) (order : (r.s 0).2.1 = G.order₀)
    (start : Routes K (G.margin h) G.digits 0 (L.num r 0))
    (room : G.margin h + h + G.margin h < K)
    (step : ∀ i < n, r.Step t L.table i) (cap : ∀ i ≤ n, ∀ c, r.value t L.table i c ≤ h) :
    L.Ready r n := by
  induction n with
  | zero => exact ⟨first,order,.start⟩
  | succ n ih =>
    have prev := ih (fun i hi => step i (by omega)) (fun i hi => cap i (by omega))
    have edge := step n (by omega)
    exact (prev.more edge (prev.no_overflow start room edge cap)).2.2

theorem no_path (first : L.Aligned (r.s 0)) (order : (r.s 0).2.1 = G.order₀)
    (start : Routes K (G.margin h) G.digits 0 (L.num r 0))
    (room : G.margin h + h + G.margin h < K)
    (step : ∀ i, r.Step t L.table i) (cap : ∀ i c, r.value t L.table i c ≤ h) :
    ¬ MaxEven (r.color t L.table) := by
  have inv (i : Nat) : L.Ready r i :=
    ready first order start room (fun j _ => step j) (fun j _ => cap j)
  have st (i : Nat) := (inv i).more (step i)
    ((inv i).no_overflow start room (step i) (fun j _ => cap j))
  let z : (data D h).Path := {
    node := L.x r
    incoming := L.y r
    action := r.action t L.table
    parent := fun _ => rfl
    update := fun i => ((inv i).actual (step i)).2 }
  let u i := (r.s i).1.1
  have shift (i) : L.prev (u (i+1)) = L.pool (u i) := by
    unfold u
    rw [(step i).2.2]
    exact L.prev_child _ _
  have track : Routing.Data.Track z L.machine G.total G.levels 0
      (fun i => L.pool (u i)) (fun i => L.inputs (u (i+1))) := by
    refine ⟨fun _ _ => L.width _,fun _ _ => L.covered _,fun _ _ _ mem => mem.1.legal h,
      fun i _ => (st i).1,?_,?_⟩
    · intro i _
      unfold pool plan
      rw [shift]
      rfl
    · intro i _
      change L.decode (r.s (i+1)) = _
      rw [(st i).2.1]
      change (L.plan (u (i+1))).go (L.y r i) = _
      unfold plan
      rw [shift]
  have finite (i : Nat) : ∃ B, Ceiling K (G.margin h) G.digits (L.num r i) B := by
    have init : Routes K (G.margin h) (0+G.digits) 0 (L.num r 0) := by simpa using start
    simpa only [Nat.zero_add] using routed_finite init (inv i).inner
      ((r.trace t L.table i).safe (fun j _ => cap j)) room
  have safe : z.Safe (G.margin h) :=
    ⟨Counter.stream (r.trace t L.table) cap,show G.margin h + G.margin h < K by omega,finite⟩
  have eq : r.color t L.table = (fun i => (data D h).pr (z.incoming i)) := by
    funext i
    exact (congrArg Fin.val ((inv i).aligned.actual (step i).1).2.1).symm
  rw [eq]
  exact Routing.Data.Handles.odd L.handles track safe (fun i => (cfg D (L.y r i)).2.1.isLt)

theorem spoils (L : Layout D h) (room : G.margin h + h + G.margin h < K)
    (p : G.P) (big : ¬G.Wins t (G.correction K) p) : ¬ G.Cheap t L.table p h := by
  rintro ⟨r,init,play⟩
  obtain ⟨first,start⟩ := L.entry (by omega) big
  rw [← init] at first start
  have order : (r.s 0).2.1 = G.order₀ := by rw [init]; rfl
  rcases play with ⟨n,stop,steps,cap⟩|⟨steps,par,cap⟩
  · have inv := ready (r := r) first order start room steps cap
    exact stop.2 ⟨_,(inv.aligned.edge stop.1).1⟩
  exact no_path first order start room steps cap par

end
end Layout

/-- One table assignment for all losing starts at once. -/
theorem simultaneous (G : Game l) (t : InputTree l) (h : Nat) :
    ∃ T : G.Table, G.Valid t T ∧ ∀ p : G.P, ¬G.Wins t (G.cost h) p → ¬G.Cheap t T p h := by
  obtain ⟨D⟩ := G.solved t (G.base h)
  let L := layout D h
  exact ⟨L.table,L.valid_table,L.spoils (by unfold base; omega)⟩

end Cost.Multi.Game
