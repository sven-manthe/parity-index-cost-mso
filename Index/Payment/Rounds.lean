import Index.Payment.Ranks

/-! The round arena in Section 8. Public histories are stored newest first.
A private mark is available only after a non-stopping answer. The peak
test includes the payment on the stopping round. The good sink needs no
further round transitions because it adds neither payments nor marks. -/

namespace Index.Payment

abbrev Public := List (Nat × Bool)

def tally (j : Nat) : Public → Nat
  | [] => 0
  | (d, yes) :: past =>
    if d < j then 0 else tally j past + if d = j ∧ yes = true then 1 else 0

def bit (b : Bool) : Nat := if b then 1 else 0

structure Controller (N : Nat) (Mem : Type := Fin N) where
  initial : Mem
  pay : Public → Mem → Nat → Bool
  update : Public → Mem → Nat → Bool → Bool → Mem

abbrev Config (Mem : Type) := Public × Mem

variable {N K : Nat} {Mem : Type} (S : Controller N Mem)

def Legal (c : Config Mem) (d : Nat) (yes : Bool) : Prop :=
  0 < d ∧ d ≤ N ∧ (S.pay c.1 c.2 d = true → yes = true)

def next (c : Config Mem) (d : Nat) (yes mark : Bool) : Config Mem :=
  ((d, yes) :: c.1, S.update c.1 c.2 d yes mark)

def BeforeSink (K : Nat) (w : Public) (d : Nat) (yes : Bool) : Prop :=
  tally d ((d, yes) :: w) ≤ d * K

inductive Reach (K : Nat) : Config Mem → Nat → Prop
  | root : Reach K ([], S.initial) 0
  | step {c q d yes} (mark : Bool) : Reach K c q → Legal S c d yes →
      BeforeSink K c.1 d yes →
      Reach K (next S c d yes mark) (if mark then 0 else q + bit (S.pay c.1 c.2 d))

def Peak (K : Nat) : Prop :=
  ∀ c q, Reach S K c q → ∀ d yes, Legal S c d yes →
    q + bit (S.pay c.1 c.2 d) ≤ K

abbrev Live (K : Nat) := {c : Config Mem // ∃ q, Reach S K c q}

inductive Edge (K : Nat) (mark : Bool) : Live S K → Live S K → Prop
  | round {c t d yes} : Legal S c.val d yes → BeforeSink K c.val.1 d yes →
      t.val = next S c.val d yes mark → Edge K mark t c

inductive Path (K : Nat) : Bool → Live S K → Live S K → Prop
  | empty (c) : Path K false c c
  | cons {c b a mark later} :
    Edge S K mark b a → Path K later c b → Path K (mark || later) c a

def Marked (K : Nat) := Path S K true

theorem path_prepend {a b c : Live S K} {mark later}
    (e : Edge S K mark b a) (p : Path S K later c b) :
    Path S K (mark || later) c a := .cons e p

theorem path_append {a b c : Live S K} {x y}
    (p : Path S K x b a) (q : Path S K y c b) :
    Path S K (x || y) c a := by
  induction p with
  | empty => exact q
  | cons e _ ih =>
    rw [Bool.or_assoc]
    exact .cons e (ih q)

theorem marked_trans {a b c : Live S K}
    (h : Marked S K a b) (g : Marked S K b c) : Marked S K a c :=
  path_append S g h

/-- An infinite execution presented in finite consecutive blocks, each
containing a mark. Each block gives a sequence of legal round transitions,
and the common endpoint includes the full public prefix and memory. The
charge can be propagated from any reachable realization of the first
endpoint because legality is independent of charge. -/
def InfinitelyMarked (K : Nat) : Prop :=
  ∃ run : Nat → Live S K, ∀ n, Marked S K (run (n + 1)) (run n)

theorem marked_wf (h : ¬ InfinitelyMarked S K) : WellFounded (Marked S K) := by
  classical
  constructor
  intro c
  apply Classical.byContradiction
  intro hn
  have step : ∀ c : {c // ¬ Acc (Marked S K) c},
      ∃ d : {d // ¬ Acc (Marked S K) d}, Marked S K d.val c.val := by
    intro ⟨c, hc⟩
    apply Classical.byContradiction
    intro hnone
    apply hc
    constructor
    intro d hd
    apply Classical.byContradiction
    intro hn'
    exact hnone ⟨⟨d, hn'⟩, hd⟩
  let seq : Nat → {c : Live S K // ¬ Acc (Marked S K) c} := fun n => Nat.rec ⟨c, hn⟩ (fun _ x => Classical.choose (step x)) n
  exact h ⟨fun n => (seq n).1, fun n => Classical.choose_spec (step (seq n))⟩

theorem path_lifts_charge {a b : Live S K} {m q}
    (p : Path S K m b a) (h : Reach S K a.val q) :
    ∃ q', Reach S K b.val q' := by
  induction p generalizing q with
  | empty => exact ⟨q, h⟩
  | @cons c b a mark later e p ih =>
    cases e with
    | round legal live eq =>
      apply ih
      rw [eq]
      exact .step mark h legal live

variable {S}

structure Lane (S : Controller N Mem) (K : Nat) where
  config : Config Mem
  charge : Nat
  reaches : Reach S K config charge

def Lane.live (x : Lane S K) : Live S K := ⟨x.config, x.charge, x.reaches⟩

def Lane.pay (d : Nat) (x : Lane S K) := S.pay x.config.1 x.config.2 d

def Lane.advance (d : Nat) (yes mark : Bool) (x : Lane S K)
    (legal : Legal S x.config d yes) (live : BeforeSink K x.config.1 d yes) :
    Lane S K :=
  ⟨next S x.config d yes mark, if mark then 0 else x.charge + bit (x.pay d),
    .step mark x.reaches legal live⟩

end Index.Payment
