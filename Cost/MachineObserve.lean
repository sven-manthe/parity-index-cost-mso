import Cost.MachineFO
import Cost.ProjectionCode

/-! Building fixed formulas by finite Boolean combinations. Each
nonempty finite label type is read from one set at distinct suffixes.
The decoder is total even when the bits fail the chosen encoding. -/
namespace Cost.Machine.Shape.Five
open Index Row.Binary Projection

variable {α β : Type}

def Definable (p : Env → Address → Prop) :=
  ∃ F : Unary, ∀ e u, F.eval e u ↔ p e u

def Observed (f : Env → Address → α) :=
  ∀ a, Definable fun e u => f e u = a

namespace Definable
variable {p q : Env → Address → Prop}

theorem congr (h : Definable p) (eq : ∀ e u, p e u ↔ q e u) : Definable q := by
  obtain ⟨F,ok⟩ := h
  exact ⟨F,fun e u => (ok e u).trans (eq e u)⟩

theorem neg (h : Definable p) : Definable fun e u => ¬p e u := by
  obtain ⟨F,ok⟩ := h
  exact ⟨.neg F,fun e u => not_congr (ok e u)⟩

theorem conj (h : Definable p) (g : Definable q) : Definable fun e u => p e u ∧ q e u := by
  obtain ⟨F,ok⟩ := h
  obtain ⟨H,yes⟩ := g
  exact ⟨.conj F H,fun e u => and_congr (ok e u) (yes e u)⟩

theorem disj (h : Definable p) (g : Definable q) : Definable fun e u => p e u ∨ q e u := by
  obtain ⟨F,ok⟩ := h
  obtain ⟨H,yes⟩ := g
  exact ⟨F.disj H,fun e u => (Unary.disj_eval ..).trans (or_congr (ok e u) (yes e u))⟩

theorem somewhere (h : Definable p) : Definable fun e _ => ∃ v, p e v := by
  obtain ⟨F,ok⟩ := h
  exact ⟨.somewhere F,fun e _ => exists_congr (ok e)⟩

theorem atRoot (h : Definable p) : Definable fun e _ => p e [] := by
  have root : Definable (fun _ u => u = []) := ⟨.root,fun _ _ => Iff.rfl⟩
  exact (root.conj h).somewhere.congr (by simp)

theorem const (a : Prop) : Definable fun _ _ => a := by
  by_cases h : a
  · exact ⟨.somewhere .root,by simp [Unary.eval,h]⟩
  · exact ⟨.neg (.somewhere .root),by simp [Unary.eval,h]⟩

theorem allList (xs : List α) (r : α → Env → Address → Prop)
    (h : ∀ a, Definable (r a)) :
    Definable fun e u => ∀ a ∈ xs, r a e u := by
  induction xs with
  | nil => exact (const True).congr (by simp)
  | cons a xs ih => exact ((h a).conj ih).congr (by simp)

theorem all (ls : Listing α) (r : α → Env → Address → Prop)
    (h : ∀ a, Definable (r a)) : Definable fun e u => ∀ a, r a e u :=
  (allList ls.elems r h).congr (by simp [ls.covers])

theorem next (h : Definable p) (d : Bool) :
    Definable fun e u => p e (u ++ [d]) := by
  obtain ⟨F,ok⟩ := h
  exact ⟨.next d F,fun e u => ok e (u ++ [d])⟩

theorem follow (h : Definable p) (s : Address) : Definable fun e u => p e (u ++ s) := by
  induction s with
  | nil => simpa
  | cons d s ih => simpa using ih.next d

theorem truth (h : Definable p) {f : Env → Address → Bool}
    (eq : ∀ e u, f e u = true ↔ p e u) : Observed f := by
  intro b
  cases b with
  | true => exact h.congr (fun e u => (eq e u).symm)
  | false => exact h.neg.congr (by simp [← eq])

end Definable

namespace Observed
variable {f : Env → Address → α} {g : Env → Address → β}

theorem prod (h : Observed f) (j : Observed g) :
    Observed fun e u => (f e u,g e u) := by
  rintro ⟨a,b⟩
  exact ((h a).conj (j b)).congr (by simp)

theorem func (ls : Listing α) (r : Env → Address → α → β)
    (h : ∀ a, Observed fun e u => r e u a) : Observed r := by
  intro y
  exact (Definable.all ls (fun a e u => r e u a = y a) (fun a => h a (y a))).congr
    (fun _ _ => funext_iff.symm)

theorem test (h : Observed f) (ls : Listing α) (r : α → Prop) :
    Definable fun e u => r (f e u) := by
  have queryAt (a : α) : Definable fun e u => ¬ (f e u = a ∧ r a) :=
    ((h a).conj (Definable.const (r a))).neg
  exact (Definable.all ls _ queryAt).neg.congr (by simp)

theorem map (h : Observed f) (ls : Listing α) (r : α → β) :
    Observed fun e u => r (f e u) := fun b => h.test ls (fun a => r a = b)

end Observed

structure Codec (α : Type) where
  symbols : Listing α
  default : α

namespace Codec
variable (c : Codec α)

abbrev Width := c.symbols.elems.length

open Classical in
noncomputable def unpack (w : Code.Decoration c.Width) : α :=
  if h : ∃ i, w i = true then c.symbols.read h.choose else c.default

noncomputable def decode (X : Bits) (u : Address) : α :=
  c.unpack (Code.decode X u)

theorem onto (f : Address → α) : ∃ X, c.decode X = f := by
  classical
  let d : Address → Code.Decoration c.Width :=
    fun u i => decide (i = c.symbols.code (f u))
  refine ⟨Code.encode d,?_⟩
  funext u
  rw [decode,Code.decode_encode]
  have yes : ∃ i, d u i = true := ⟨c.symbols.code (f u),by simp [d]⟩
  rw [unpack,dite_eq_left yes,of_decide_eq_true yes.choose_spec,Listing.read_code]

theorem observed (n : Name) : Observed fun e => c.decode (e n) := by
  have read : Observed fun e u => Code.decode (w := c.Width) (e n) u := by
    apply Observed.func (Listing.fin _)
    intro i
    have bit : Definable (fun e u => e n u = true) := ⟨.member n,fun _ _ => Iff.rfl⟩
    exact (bit.follow (Code.suffix i)).truth (fun _ _ => Iff.rfl)
  exact read.map (Listing.arr _ .bool) c.unpack

end Codec

end Cost.Machine.Shape.Five
