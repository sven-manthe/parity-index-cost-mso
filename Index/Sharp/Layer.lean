import Index.Sharp.Engine

/-! One finite layer, parameterized by the engine on smaller ranks.
A checked emission is optional. Its enabling bit is supplied by the
move. No information about counter values enters the transition table. -/
namespace Index.Sharp
variable {X : Type}

namespace Layer
variable (A : Alg X)

abbrev Mem := A.M × (A.M → Option A.M)
abbrev Key := A.M × A.M
abbrev Out := Option (A.M × Option (Key A))

def blank : Mem A := (A.one,fun _ => none)

def update (q : Mem A) (y : A.M) : Mem A :=
  (A.mul q.1 y,fun p => if p = A.mul q.1 y then some A.one else
    (q.2 p).map (fun z => A.mul z y))

def ret (q : Mem A) (y : A.M) : Option A.M :=
  (q.2 (A.mul q.1 y)).map (fun z => A.mul z y)

def tick (q : Mem A) (y : A.M) (c : Key A) : SOp :=
  if A.sharp c.2 ≠ c.2 ∧ c.1 = A.mul q.1 y ∧
    (q.2 c.1).map (fun z => A.mul z y) = some c.2 then .increment else .hold

def clear (checked : Option (Key A)) (c : Key A) : SOp :=
  if checked = some c then .checkReset else .clear

def flag (P : A.M) (q : Mem A) (y : A.M) : Nat :=
  match ret A q y with
  | none => 0
  | some x => if A.signal (A.mul P (A.mul q.1 y)) x then 1 else 0

def emit (r : Nat) (q : Mem A) (y : A.M) (u : Key A → Bool) : Out A :=
  let p := A.mul q.1 y
  if A.rank p = r then
    match ret A q y with
    | none => none
    | some x => if A.sharp x ≠ x ∧ u (p,x) = true then
        some (A.mul p (A.sharp x), some (p,x))
      else none
  else some (p,none)

def press (k : Nat) (v : Key A → Nat) (c : Key A) : Bool := decide (k < v c)

end Layer

namespace Engine
open Layer
variable {A : Alg X} (D : Engine A)

abbrev Ctrl := Mem A × D.Q
abbrev Move := (Key A → Bool) × D.U
abbrev Reg := Sum (Key A) D.C

def drive (q : D.Ctrl) (y : A.M) (u : D.Move) (o : Out A) :
    D.Ctrl × Nat × (D.Reg → SOp) :=
  match o with
  | none => ((update A q.1 y,q.2),flag A (D.total q.2) q.1 y,
      Sum.elim (tick A q.1 y) (fun _ => .hold))
  | some (z,c) =>
    let t := D.step q.2 z u.2
    ((blank A,t.1),t.2.1+2,Sum.elim (clear A c) t.2.2)

def run (r : Nat) (q : D.Ctrl) (y : A.M) (u : D.Move) :=
  D.drive q y u (emit A r q.1 y u.1)

def select (r k : Nat) (q : D.Ctrl) (y : A.M) (v : D.Reg → Nat) : D.Move :=
  let w := press A k (fun c => v (.inl c))
  let z := match emit A r q.1 y w with
    | none => A.one
    | some (a,_) => a
  (w,D.greedy k q.2 z (fun c => v (.inr c)))

theorem selected_safe (r k : Nat) (q : D.Ctrl) (y : A.M) (v : D.Reg → Nat) (c : D.Reg) :
    (D.run r q y (D.select r k q y v)).2.2 c = .checkReset → k < v c := by
  let w := press A k (fun c => v (.inl c))
  unfold run
  change (D.drive _ _ _ (emit A r q.1 y w)).2.2 c = .checkReset → _
  generalize he : emit A r q.1 y w = o
  cases o with
  | none =>
    cases c with
    | inl a => simp [drive,tick]; split <;> simp
    | inr a => simp [drive]
  | some a =>
    obtain ⟨z,d⟩ := a
    cases c with
    | inr a =>
      change (D.step q.2 z (D.select r k q y v).2).2.2 a = _ → _
      unfold select
      dsimp only
      rw [show emit A r q.1 y (press A k (fun c => v (.inl c))) = _ from he]
      exact D.safe k _ _ (fun c => v (.inr c)) a
    | inl a =>
      change clear A d a = _ → _
      intro h
      have ha : d = some a := by
        unfold clear at h
        split at h
        · assumption
        contradiction
      subst d
      unfold emit at he
      dsimp only at he
      split at he
      · split at he
        · contradiction
        · split at he
          · rename_i h
            have e := (Prod.mk.inj (Option.some.inj he)).2
            rw [← Option.some.inj e]
            exact of_decide_eq_true h.2
          contradiction
      · simp at he

def layer (r : Nat) : Engine A :=
  let keys := A.elts.prod A.elts
  letI := D.eqQ
  letI := D.eqU
  letI := A.elts.decFunc (Y := Option A.M)
  letI := keys.decFunc (Y := Bool)
  { Q := D.Ctrl
    U := D.Move
    C := D.Reg
    start := (blank A,D.start)
    states := (A.elts.prod (A.elts.func A.elts.option)).prod D.states
    eqQ := inferInstance
    choices := (keys.func Listing.bool).prod D.choices
    eqU := inferInstance
    counters := ⟨keys.elems.map Sum.inl ++ D.counters.elems.map Sum.inr, by
      intro c
      cases c with
      | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a,keys.covers a,rfl⟩)
      | inr a => exact List.mem_append_right _ (List.mem_map.mpr ⟨a,D.counters.covers a,rfl⟩)⟩
    total := fun q => A.mul (D.total q.2) q.1.1
    step := D.run r
    greedy := D.select r
    safe := D.selected_safe r }

/-- An unreachable target for emissions below the least rank. -/
def bottom (A : Alg X) : Engine A where
  Q := Unit
  U := Unit
  C := Unit
  start := ()
  states := ⟨[()],by simp⟩
  counters := ⟨[()],by simp⟩
  choices := ⟨[()],by simp⟩
  eqQ := inferInstance
  eqU := inferInstance
  total := fun _ => A.one
  step := fun _ _ _ => ((),0,fun _ => .hold)
  greedy := fun _ _ _ _ => ()
  safe := by simp

def cascade (A : Alg X) : Nat → Engine A
  | 0 => bottom A
  | r+1 => (cascade A r).layer (r+1)

end Engine
end Index.Sharp
