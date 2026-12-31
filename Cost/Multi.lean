import Cost.Orders
import Cost.CounterSafe
import Cost.Ranks
import Index.Pair.Solve

/-! Games with several independent B counters. An unlisted reply is
a successful exit. The bound is tested even if play stops at the vertex
just reached. Priorities are carried by the target of an edge. -/
namespace Cost.Multi
open Index Index.Round
open Cost.Counter

structure Game (l : Nat) where
  states : Nat
  actions : Nat
  replies : Nat
  digits : Nat
  pairs : Nat
  enabled : Fin l → Fin states → Fin actions → Bool
  offered : Fin l → Fin states → Fin actions → Fin (replies+1) → Bool
  dir : Fin l → Fin states → Fin actions → Fin (replies+1) → Bool
  target : Fin l → Fin states → Fin actions → Fin (replies+1) → Fin states
  color : Fin l → Fin states → Fin actions → Fin (replies+1) → Fin (2*(pairs+1))
  ops : Fin l → Fin states → Fin actions → Fin (replies+1) → Ops (Fin digits)

namespace Game
variable {l : Nat} (G : Game l)
abbrev Q := Fin G.states
abbrev U := Fin G.actions
abbrev D := Fin (G.replies+1)
abbrev C := Fin G.digits
abbrev P := List Bool × G.Q
abbrev Priority := Fin (2*(G.pairs+1))
abbrev V (Y : Type) := G.P × G.Priority × Y
abbrev Order := Counter.Order (List.finRange G.digits)
abbrev Raw := G.Order × Nat
abbrev Counts := Values G.C
abbrev total := G.states * factorial G.digits
abbrev levels := G.pairs+1
def order₀ : G.Order := Counter.init _
def raw₀ : G.Raw := (G.order₀,0)
def start {Y : Type} (p : G.P) (y : Y) : G.V Y := (p,⟨0,by omega⟩,y)

variable (t : InputTree l)

def enabledAt (p : G.P) (a : G.U) := G.enabled (t p.1) p.2 a = true
def offeredAt (p : G.P) (a : G.U) (d : G.D) := G.offered (t p.1) p.2 a d = true
def nextPos (p : G.P) (a : G.U) (d : G.D) : G.P :=
  (p.1 ++ [G.dir (t p.1) p.2 a d],G.target (t p.1) p.2 a d)
def opAt (p : G.P) (a : G.U) (d : G.D) := G.ops (t p.1) p.2 a d
def prAt (p : G.P) (a : G.U) (d : G.D) := G.color (t p.1) p.2 a d

structure Monitor where
  Y : Type
  ok : Y → Prop
  step : Y → Ops G.C → Y

variable {G}

def advance (M : G.Monitor) (v : G.V M.Y) (a : G.U) (d : G.D) : G.V M.Y :=
  (G.nextPos t v.1 a d,G.prAt t v.1 a d,M.step v.2.2 (G.opAt t v.1 a d))

def board (M : G.Monitor) : Index.Pair.Game where
  V := G.V M.Y
  U := G.U
  D := G.D
  defaultD := 0
  legal := fun v a => M.ok v.2.2 ∧ G.enabledAt t v.1 a
  next := advance t M
  pr := fun _ v => v.2.1.val

def exits (M : G.Monitor) : (board t M).Exit where
  stop := fun v a d => ¬G.offeredAt t v.1 a d
  ok := fun _ _ _ => True

variable (G)

def original (b : Nat) : G.Monitor where
  Y := G.Counts
  ok v := ∀ i, v i ≤ b
  step v op := act op v

def compressed (K : Nat) : G.Monitor where
  Y := G.Raw
  ok v := v.2 < K^G.digits
  step v op := (Counter.next v.1 op,Counter.advance K v.2 (emit op v.1.val))

def Wins (b : Nat) (p : G.P) :=
  (board t (G.original b)).win (exits t (G.original b)) (G.start p (fun _ : G.C => 0))

abbrev Config := G.V G.Raw

def Lost (K : Nat) (x : G.Config) :=
  ¬ (board t (G.compressed K)).win (exits t (G.compressed K)) x

abbrev Defense (K : Nat) :=
  (board t (G.compressed K)).Defense (exits t (G.compressed K)) (G.Lost t K)

theorem solved (K : Nat) : Nonempty (G.Defense t K) :=
  (board t (G.compressed K)).solved (exits t (G.compressed K)) (fun _ => 2*G.levels)
    (fun v _ _ _ _ _ => v.2.1.isLt)

theorem order_length (ord : G.Order) : ord.val.length = G.digits := by
  simpa using ord.property.length_eq

def correction (K : Nat) := series K G.digits - 1


variable {G t} {K : Nat}

/-- A strategy avoiding overflow suffices for the stated original
counter bound. The memory also keeps the true counter values. -/
theorem required (pos : 0 < K) {p : G.P} (big : ¬ G.Wins t (G.correction K) p) :
    G.Lost t K (G.start p G.raw₀) := by
  classical
  rintro ⟨P,x,init⟩
  let cfg (s : P.S) : G.Config := P.pos s
  let S := {r : P.S × G.Counts // Credit K G.digits
    (cfg r.1).2.2.1.val r.2 (cfg r.1).2.2.2}
  let v (s : S) : G.V G.Counts := ((cfg s.val.1).1,(cfg s.val.1).2.1,s.val.2)
  let a (s : S) : G.U := P.play s.val.1
  have upd (s : S) (d : G.D) : ∃ y : S, G.offeredAt t (v s).1 (a s) d →
      y.val.1 = P.update s.val.1 d ∧ v y = advance t (G.original (G.correction K)) (v s) (a s) d := by
    by_cases h : G.offeredAt t (v s).1 (a s) d
    · have eq : cfg (P.update s.val.1 d) =
          advance t (G.compressed K) (cfg s.val.1) (a s) d :=
        P.step _ _ (fun stop => stop h)
      let op := G.opAt t (v s).1 (a s) d
      have c := Credit.step s.property (G.order_length _) (P.legal _).1 pos op
      let z : S := ⟨(P.update s.val.1 d,act op s.val.2),by dsimp only; rw [eq]; exact c⟩
      exact ⟨z,fun _ => ⟨rfl,by simp only [v,z,eq]; rfl⟩⟩
    exact ⟨s,fun yes => False.elim (h yes)⟩
  let f s d := (upd s d).choose
  have hf s d := (upd s d).choose_spec
  have live (s : S) (d : G.D) (h : G.offeredAt t (v s).1 (a s) d) :
      ¬ (exits t (G.compressed K)).stop (P.pos s.val.1) (P.play s.val.1) d :=
    fun stop => stop h
  have good (s : S) : (board t (G.original (G.correction K))).legal (v s) (a s) := by
    refine ⟨fun i => ?_,(P.legal _).2⟩
    have low := Credit.lt s.property (G.order_length _) (P.legal _).1 i
    change s.val.2 i ≤ series K G.digits - 1
    omega
  have init' : cfg x = G.start p G.raw₀ := init
  let y : S := ⟨(x,fun _ => 0),by
    dsimp only; rw [init']
    exact Credit.initial List.mem_finRange List.length_finRange⟩
  apply big
  refine ⟨⟨S,v,a,f,good,fun _ _ _ => trivial,?_,?_⟩,y,?_⟩
  · intro s d ns
    exact (hf s d (Classical.byContradiction ns)).2
  · intro s d ns steps
    have ok (i) : G.offeredAt t (v (s i)).1 (a (s i)) (d i) :=
      Classical.byContradiction (ns i)
    apply P.inf (fun i => (s i).val.1) d (fun i => live _ _ (ok i))
    intro i
    rw [steps i]
    exact (hf _ _ (ok i)).1
  · change v y = _
    simp only [v,y,init']
    rfl

variable (D : G.Defense t K)
def edge (x y : G.Config) := G.Lost t K x ∧
  ∃ a : G.U, (board t (G.compressed K)).legal x a ∧
    ¬ (exits t (G.compressed K)).stop x a (D.reply x a) ∧
    y = advance t (G.compressed K) x a (D.reply x a)

def priority (x : G.Config) := x.2.1.val

theorem reject (s : Nat → G.Config) (e : ∀ i, edge D (s i) (s (i+1))) :
    ¬ MaxEven (fun i => priority (s i)) := by
  obtain ⟨a,h⟩ := Classical.axiomOfChoice (fun i => (e i).2)
  exact fun fair => D.inf s a (e 0).1 (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2) (fun _ => fair)

end Game
end Cost.Multi
