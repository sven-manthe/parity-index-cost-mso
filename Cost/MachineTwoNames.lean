import Cost.MachineFOCompile

/-! Literal first-order contexts. A hole carries the name of the
variable at which to insert the argument. Each plug uses a unary
formula with that free name, rebinding the other name as needed. -/
namespace Cost.Machine.Shape.Five

def FO.Free (v : Bool) : FO → Prop
  | .member _ x => x = v
  | .successor _ x y => x = v ∨ y = v
  | .neg a => a.Free v
  | .conj a b => a.Free v ∨ b.Free v
  | .ex x a => x ≠ v ∧ a.Free v

def Scoped (a : Bool → FO) := ∀ x v, (a x).Free v → x = v
def Closed (a : FO) := ∀ v, ¬ a.Free v

inductive Template where
  | hole (x : Bool)
  | neg (K : Template)
  | conj (F : FO) (K : Template)
  | ex (x : Bool) (K : Template)
deriving DecidableEq

def Template.insert (a : Bool → FO) : Template → FO
  | .hole x => a x
  | .neg K => .neg (K.insert a)
  | .conj F K => .conj F (K.insert a)
  | .ex x K => .ex x (K.insert a)

def iterateTemplate (C : Bool → Template) (B : Bool → FO) : Nat → Bool → FO
  | 0 => B
  | n+1 => fun x => (C x).insert (iterateTemplate C B n)

def Context.compile (x : Bool) : Context → Template
  | .hole => .hole x
  | .neg K => .neg (K.compile x)
  | .conj F K => .conj (F.compile x) (K.compile x)
  | .next d K => .ex (!x) (.conj (.successor d x (!x)) (K.compile (!x)))
  | .somewhere K => .ex (!x) (K.compile (!x))

def Context.close (K : Context) : Template :=
  .ex false (.conj (Unary.root.compile false) (K.compile false))

theorem unary_scoped (F : Unary) : Scoped F.compile := by
  intro x v
  induction F generalizing x with
  | member => exact id
  | root => cases x <;> cases v <;> simp [Unary.compile,FO.Free]
  | neg _ ih => exact ih x
  | conj _ _ i j => exact fun h => Or.elim h (i x) (j x)
  | next | somewhere => cases x <;> cases v <;> simp [Unary.compile,FO.Free]

theorem Context.scoped (K : Context) (a : Bool → FO) (h : Scoped a) :
    Scoped fun x => (K.compile x).insert a := by
  intro x v
  induction K generalizing x with
  | hole => exact h x v
  | neg _ ih => exact ih x
  | conj F _ ih => exact fun e => Or.elim e (unary_scoped F x v) (ih x)
  | next | somewhere => cases x <;> cases v <;> simp [compile,Template.insert,FO.Free]

theorem Context.closed (K : Context) (a : Bool → FO) (h : Scoped a) :
    Closed (K.close.insert a) := by
  intro v
  change ¬(false ≠ v ∧ ((Unary.root.compile false).Free v ∨
    ((K.compile false).insert a).Free v))
  rintro ⟨diff,occurs⟩
  exact diff (Or.elim occurs (unary_scoped _ _ _) (K.scoped _ h _ _))

theorem Context.insert_compile (K : Context) (F : Unary) (x : Bool) :
    (K.compile x).insert F.compile = (K.fill F).compile x := by
  induction K generalizing x <;> simp_all only [fill,compile,Unary.compile,Template.insert]

theorem Context.iter_compile (K : Context) (F : Unary) (n : Nat) :
    iterateTemplate K.compile F.compile n = (K.iter F n).compile := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [iterateTemplate,ih,insert_compile,iter]

def Family (Φ : Template) (C : Bool → Template) (B : Bool → FO) (n : Nat) :=
  ∃ b, ∀ T, ∃ X, ∀ U, ∃ P Z,
    (Φ.insert (iterateTemplate C B n)).eval (assign T X U P Z) (fun _ => []) ∧
      AtMost (fun u => Z u = true) b

theorem family (Φ K : Context) (B : Unary) :
    Family Φ.close K.compile B.compile = Sentence Φ K B := by
  funext n
  unfold Family Sentence
  rw [Context.iter_compile]
  simp only [Context.close,Template.insert,Context.insert_compile,Unary.close]

/-- The five individual set quantifiers, two first-order names,
one occurrence in each context and one positive size atom. -/
theorem five_sets :
    ∃ (Φ : Template) (C : Bool → Template) (B : Bool → FO),
      Scoped B ∧
      (∀ a, Scoped a → Scoped (fun x => (C x).insert a)) ∧
      (∀ a, Scoped a → Closed (Φ.insert a)) ∧
      Complete SigmaOne (Family Φ C B) ∧ ¬ DecidableProblem (Family Φ C B) ∧
      ¬ SigmaOne (fun n => ¬ Family Φ C B n) := by
  obtain ⟨Φ,K,B,claims⟩ := complete
  refine ⟨Φ.close,K.compile,B.compile,unary_scoped B,K.scoped,Φ.closed,?_⟩
  rw [family]
  exact claims

end Cost.Machine.Shape.Five
