import Cost.Logic
import Cost.MachineRoutes
import Index.OddSplice

/-! Local finite records for a private answer. There is one selected
ray, with arbitrary padding after a finite answer. Quiet labels force
an infinite skip tail. A numerical terminal can only be entered by
the first declared payment. Its hot bit propagates backwards up to
the last reset, requiring the payment targets in the counted set. -/
namespace Cost.Machine.Shape.Answer
open Index Index.Factor Row.Binary

inductive Phase where
  | work | stop | done | quiet | dead
deriving DecidableEq

def Phase.initial (p : Phase) := p ≠ .done ∧ p ≠ .dead
def Phase.success (p : Phase) := p ≠ .work ∧ p ≠ .dead

variable (G : Game)
structure Record where
  q : Fin G.states
  m : G.Move
  phase : Phase
  hot : Bool
deriving DecidableEq

abbrev Message := Bool × Bool × Record G
abbrev Annotation := Address → Message G

def records : Listing (Record G) :=
  let phases : Listing Phase := ⟨[.work,.stop,.done,.quiet,.dead],by intro x; cases x <;> simp⟩
  let all := (Listing.fin G.states).prod
    ((Listing.fin G.moves).prod (phases.prod Listing.bool))
  ⟨all.elems.map (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩),
   fun x => List.mem_map.mpr ⟨(x.q,x.m,x.phase,x.hot),all.covers _,rfl⟩⟩

def messages : Listing (Message G) := .prod .bool (.prod .bool (records G))

variable {G} (t : G.Tree) (U : G.Table) (root : Fin G.states) (Z : Monadic)

/-- The input label and table at the source, and payment bit at the
target, are the only external data needed for this edge. -/
def Link (u : Address) (x : Record G) (d : Bool) (y : Record G) : Prop :=
  let p := (u,x.q)
  let a := x.m
  let r := U.reply p a
  let act := Game.action t U p a
  let live := Game.legal t p a ∧ Game.listed t p a r ∧
    (u ++ [d],y.q) = Game.dest t p a r
  match x.phase with
  | .work => live ∧ y.phase ≠ .dead ∧ (y.phase = .done ↔ Game.Marked t U p a) ∧
      (y.hot = true → act ≠ .reset → x.hot = true ∧ (act = .pay → Z (u ++ [d])))
  | .quiet => live ∧ act = .skip ∧ y.phase = .quiet
  | .stop => Game.legal t p a ∧ (¬ ∃ j, Game.listed t p a j) ∧ y.phase = .dead
  | .done => x.hot = true ∧ y.phase = .dead
  | .dead => y.phase = .dead

def Ray (P : Annotation G) :=
  (P []).1 = true ∧ ∀ u d, (P (u ++ [d])).1 = true ↔ (P u).1 = true ∧ d = (P u).2.1

def Local (P : Annotation G) :=
  Ray P ∧ (P []).2.2.q = root ∧ (P []).2.2.phase.initial ∧
    (∀ u, (P u).1 = true →
      Link t U Z u (P u).2.2 (P u).2.1 (P (u ++ [(P u).2.1])).2.2) ∧
    ∃ u, (P u).1 = true ∧ (P u).2.2.phase.success

def Stream (δ : Nat → Bool) (x : Nat → Record G) :=
  (x 0).q = root ∧ (x 0).phase.initial ∧
    (∀ i, Link t U Z (Odd.pref δ i) (x i) (δ i) (x (i+1))) ∧
    ∃ i, (x i).phase.success

variable {t U root Z} {δ : Nat → Bool}

theorem snoc (u : Address) (d : Bool) :
    Odd.pref δ (u ++ [d]).length = u ++ [d] ↔
      Odd.pref δ u.length = u ∧ d = δ u.length := by
  rw [List.length_append,show [d].length = 1 from rfl,Odd.pref_succ]
  constructor
  · intro eq
    obtain ⟨e,f⟩ := List.append_inj eq (by simp)
    exact ⟨e,by simpa using f.symm⟩
  · rintro ⟨e,rfl⟩
    rw [e]

def alongRay (δ : Nat → Bool) (x : Nat → Record G) (u : Address) : Message G :=
  (decide (Odd.pref δ u.length = u),δ u.length,x u.length)

theorem stream_local {x : Nat → Record G} (h : Stream t U root Z δ x) :
    Local t U root Z (alongRay δ x) := by
  obtain ⟨q,st,link,i,ok⟩ := h
  refine ⟨⟨by simp [alongRay],fun u d => ?_⟩,q,st,?_,Odd.pref δ i,?_,?_⟩
  · simp only [alongRay,decide_eq_true_eq,snoc]
  · intro u onPath
    have eq := of_decide_eq_true onPath
    simpa [alongRay,eq] using link u.length
  · simp [alongRay]
  · simpa [alongRay] using ok

theorem ray {P : Annotation G} (path : Ray P) :
    ∃ δ, (∀ i, (P (Odd.pref δ i)).1 = true) ∧
      (∀ i, δ i = (P (Odd.pref δ i)).2.1) ∧
      ∀ u, (P u).1 = true ↔ Odd.pref δ u.length = u := by
  let node : Nat → Address := Nat.rec [] (fun _ u => u ++ [(P u).2.1])
  let δ := fun i => (P (node i)).2.1
  have eq (i) : Odd.pref δ i = node i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Odd.pref_succ,ih]
  have dir (i) : δ i = (P (Odd.pref δ i)).2.1 := by rw [eq]
  have yes (u) : (P u).1 = true ↔ Odd.pref δ u.length = u := by
    induction u using snoc_induction with
    | root => simp [path.1]
    | child u d ih =>
      rw [path.2,ih,snoc]
      apply and_congr_right
      intro hu
      rw [dir,hu]
  exact ⟨δ,fun i => (yes _).mpr (by simp),dir,yes⟩

theorem local_stream {P : Annotation G} (h : Local t U root Z P) :
    ∃ δ x, Stream t U root Z δ x := by
  obtain ⟨path,q,st,link,u,onPath,ok⟩ := h
  obtain ⟨δ,all,dir,yes⟩ := ray path
  refine ⟨δ,fun i => (P (Odd.pref δ i)).2.2,q,st,?_,u.length,?_⟩
  · intro i
    dsimp only
    rw [Odd.pref_succ,dir]
    exact link _ (all i)
  · dsimp only; rw [(yes _).mp onPath]; exact ok

end Cost.Machine.Shape.Answer
