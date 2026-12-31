import Cost.PilotLoops
import Cost.PilotQuant
import Cost.PilotCard

/-! A stack entry specifies only the language of its table. The
rest of the stack is never inspected by an atomic instruction. -/
namespace Cost.Computation
open Index Index.Factor Pilot

abbrev Spec := Nat → Prop
abbrev Pred (k : Nat) := Track k → Prop

def push {k : Nat} (P : Pred k) (s : Spec) : Spec := fun z =>
  (∃ A : Table (count k), table A = head z ∧ ∀ t, A.accepts t ↔ P (read t)) ∧ s (tail z)

structure Rule where
  Args : Type
  key : Args → Nat
  before : Nat → Args → Spec → Spec
  after : Nat → Args → Spec → Spec
  build : ∀ {X : Type 1} {e : X → Store} {n : Nat}
    (b : X → Nat) (a : X → Args) (z : X → Nat) (s : X → Spec),
    Builds e n b → Builds e n (fun x => key (a x)) → Builds e n z →
    (∀ x, before (b x) (a x) (s x) (z x)) → Makes e n (fun x => after (b x) (a x) (s x))

variable {X : Type 1} {e : X → Store} {n : Nat} {k : X → Nat}
  {P : ∀ x, Pred (k x)} {s : X → Spec} {z : X → Nat}

theorem putLang (r : Lang e n P) (h : Builds e n z) (ok : ∀ x, s x (z x)) :
    Makes e n (fun x => push (P x) (s x)) := by
  obtain ⟨A,b,g⟩ := r
  refine ⟨_,b.pair h,fun x => ?_⟩
  simp only [push,head,tail,select_pair]
  exact ⟨⟨A x,rfl,g x⟩,ok x⟩

theorem getLang (h : Builds e n z) (ok : ∀ x, push (P x) (s x) (z x)) : Lang e n P := by
  obtain ⟨A,hA⟩ := Classical.axiomOfChoice (fun x => (ok x).1)
  exact ⟨A,h.head.congr (fun x => (hA x).1.symm),fun x => (hA x).2⟩

namespace Rule

def atom (A : Nat → Type) (param : ∀ k, A k → Nat) (f : ∀ k, Nat → A k → Pred k)
    (prog : ∀ {Y : Type 1} {d : Y → Store} {m} {l b : Y → Nat} (a : ∀ y, A (l y)),
      Builds d m l → Builds d m b → Builds d m (fun y => param (l y) (a y)) →
      Lang d m (fun y => f (l y) (b y) (a y))) : Rule where
  Args := Σ i, A i
  key a := pair a.1 (param a.1 a.2)
  before _ _ s := s
  after b a s := push (f a.1 b a.2) s
  build := by
    intro Y d m b a z s hb ha hz ok
    have l := ha.head
    have j := ha.tail
    simp only [head,tail,select_pair] at l j
    exact putLang (prog (fun y => (a y).2) l hb j) hz ok

def unary (f : ∀ k, Pred k → Pred k)
    (prog : ∀ {Y : Type 1} {d : Y → Store} {m} {l : Y → Nat}
      {R : ∀ y, Pred (l y)}, Lang d m R → Lang d m (fun y => f (l y) (R y))) : Rule where
  Args := Σ i, Pred i
  key a := a.1
  before _ a s := push a.2 s
  after _ a s := push (f a.1 a.2) s
  build := by
    intro Y d m b a z s hb ha hz ok
    exact putLang (prog (getLang hz ok)) hz.tail (fun y => (ok y).2)

def binary (f : ∀ k, Pred k → Pred k → Pred k)
    (prog : ∀ {Y : Type 1} {d : Y → Store} {m} {l : Y → Nat}
      {R S : ∀ y, Pred (l y)}, Lang d m R → Lang d m S →
      Lang d m (fun y => f (l y) (R y) (S y))) : Rule where
  Args := Σ i, Pred i × Pred i
  key a := a.1
  before _ a s := push a.2.1 (push a.2.2 s)
  after _ a s := push (f a.1 a.2.1 a.2.2) s
  build := by
    intro Y d m b a z s hb ha hz ok
    have two := getLang hz.tail (fun y => (ok y).2)
    exact putLang (prog (getLang hz ok) two) hz.tail.tail (fun y => (ok y).2.2)

def binder (f : ∀ k, Pred (k+1) → Pred k)
    (prog : ∀ {Y : Type 1} {d : Y → Store} {m} {l : Y → Nat}
      {R : ∀ y, Pred (l y+1)}, Builds d m l → Lang d m R →
      Lang d m (fun y => f (l y) (R y))) : Rule where
  Args := Σ i, Pred (i+1)
  key a := a.1
  before _ a s := push a.2 s
  after _ a s := push (f a.1 a.2) s
  build := by
    intro Y d m b a z s hb ha hz ok
    exact putLang (prog ha (getLang hz ok)) hz.tail (fun y => (ok y).2)

end Rule
end Cost.Computation
