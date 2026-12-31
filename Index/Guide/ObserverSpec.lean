import Index.FiniteWords

/-! Interface to deterministic parity observers for complements of
nondeterministic parity word languages. -/
namespace Index.Guide

structure Observer (l : Nat) where
  Q : Type
  -- Running the observer only needs the transition functions.
  states : Thunk (Listing Q)
  eq : DecidableEq Q
  start : Q
  step : Q → Fin l → Q
  priority : Q → Fin l → Nat

def Observer.state {l : Nat} (D : Observer l) (s : Nat → Fin l) : Nat → D.Q
  | 0 => D.start
  | i+1 => D.step (D.state s i) (s i)

structure Determinizer where
  make : {l : Nat} → WordTable l → Observer l
  correct : ∀ {l} (T : WordTable l), T.counters = 0 → ∀ s,
    MaxEven (fun i => (make T).priority ((make T).state s i) (s i)) ↔ ¬T.machine.low s 0

end Index.Guide
