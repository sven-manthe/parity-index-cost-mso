import Cost.Table
import Cost.Digits

namespace Cost.Row
open Index.Round

structure Mark where
  yes : Bool
  slot : Nat
deriving DecidableEq, Inhabited

abbrev Addr := List Mark

structure Tree (α : Type) where
  len : Addr → Nat
  bot : Addr → Nat → α
  top : Addr → Nat → α
  flag : Addr → Nat → Bool
  stop : Addr → Mark → Prop

variable {α : Type} (T : Tree α)

def Valid (r : Addr) (e : Mark) :=
  e.slot < T.len r ∧ (e.yes = false → 0 < e.slot)

def Effective (r : Addr) (e : Mark) (d : Nat) :=
  if e.yes then
    1 ≤ d ∧ (d = 1 ∨ (d-2 < e.slot ∧ T.flag r (d-2) = false ∧ 2 ≤ d)) ∧
    ∀ j < e.slot, T.flag r j = false → j+2 ≤ d
  else d = e.slot

inductive Live : Addr → Prop
  | root : Live []
  | next {r e} : Live r → Valid T r e → ¬ T.stop r e → Live (r ++ [e])

structure Guard : Prop where
  pos : ∀ r, Live T r → 0 < T.len r
  stop : ∀ r e, Live T r → Valid T r e → T.stop r e →
    e.yes = true ∧ Effective T r e 1
  units : ∀ (r : Nat → Addr) (e : Nat → Mark),
    (∀ i, Live T (r i)) → (∀ i, Valid T (r i) (e i)) →
    (∀ i, r (i+1) = r i ++ [e i]) →
    Eventually (fun i => ¬ ((e i).yes = true ∧ Effective T (r i) (e i) 1))

def Mismatches (k : Nat) :=
  ∀ r : Nat → Addr, (∀ i, Live T (r i)) → (∀ i, k+1 < T.len (r i)) →
    (∀ i, r (i+1) = r i ++ [⟨false,T.len (r i)-1⟩]) →
    Often (fun i => ∃ j < k, T.top (r i) j ≠ T.bot (r (i+1)) j)

inductive Choice where
  | length
  | test (p : Nat) (e : Mark)
deriving DecidableEq, Inhabited

abbrev Deco := Addr → Choice

variable (X : Deco)
def Legal := ∀ r, Live T r → ∀ p e, X r = .test p e →
    p < e.slot ∧ Valid T r e ∧ ∃ d, Effective T r e d ∧ p+2 ≤ d

def Mismatch (r : Addr) (p : Nat) :=
  ∃ s q e, r = s ++ [e] ∧ X s = .test q e ∧ T.top s q ≠ T.bot r p

def Exc (r : Addr) (p : Nat) (e : Mark) :=
  Mismatch T X r p ∨ (e.yes = true ∧ Effective T r e (p+2))


inductive Loc where
  | row (r : Addr) (name : Bool)
  | digit (r : Addr) (h : Nat) (name frozen : Bool)
  | halt
deriving DecidableEq, Inhabited

/-- False denotes a, true denotes c. The higher bit is ignored when frozen. -/
inductive Main (last : Bool) (exc : Prop) (name frozen higher : Bool) : Bool → Op → Prop
  | skip (ok : ¬ (last = true ∧ exc ∧ name = true ∧ frozen = false ∧ higher = true)) :
      Main last exc name frozen higher name .skip
  | pay (u : frozen = false) (eq : higher = false) (src : name = last) :
      Main last exc name frozen higher (!name) .pay
  | reset (b : last = true) (src : name = false ↔ exc) :
      Main last exc name frozen higher true .reset

inductive Side (name frozen higher : Bool) : Bool → Op → Prop
  | pay (u : frozen = false) (hi : higher = true) : Side name frozen higher true .pay
  | reset (f : frozen = true) : Side name frozen higher false .reset
  | skip (f : frozen = true) (a : name = false) (yes : Bool) :
      Side name frozen higher yes .skip

open Classical in
noncomputable def dest (r : Addr) (e : Mark) (a : Bool) : Loc :=
  if T.stop r e then .halt else .row (r ++ [e]) a

inductive Step : Loc → Bool → Op → Loc → Prop
  | enter {r a p e hi} (test : X r = .test p e) :
      Step (.row r a) hi .skip (.digit r 0 a false)
  | more {r h a f hi p e u o} (test : X r = .test p e) (lt : h < p)
      (move : Main false False a f hi u o) :
      Step (.digit r h a f) hi o (.digit r (h+1) u (f || !hi))
  | main {r p a f hi e u o} (test : X r = .test p e)
      (move : Main true (Exc T X r p e) a f hi u o) :
      Step (.digit r p a f) hi o (.row (r ++ [e]) u)
  | side {r h a f hi p e y u o} (test : X r = .test p e) (le : h ≤ p)
      (move : Side a f hi y o) :
      Step (.digit r h a f) hi o (dest T r ⟨y,h⟩ u)

structure Plan (b : Nat) where
  S : Type
  loc : S → Loc
  charge : S → Nat
  higher : S → Bool
  init : Bool → S
  init_loc : ∀ a, loc (init a) = .row [] a
  init_charge : ∀ a, charge (init a) = 0
  cap : ∀ s, charge s ≤ b
  length : ∀ s r a, loc s = .row r a → X r = .length → charge s + T.len r ≤ b
  link : S → Op → S → Prop
  step : ∀ s o l, Step T X (loc s) (higher s) o l →
    ∃ t, loc t = l ∧ charge t = o.act (charge s) ∧ link s o t
  fair : ∀ (s : Nat → S) (o : Nat → Op), (∀ i, link (s i) (o i) (s (i+1))) →
    Eventually (fun i => o i ≠ .reset)

structure Public (n : Nat) where
  word : Addr → Digits.Word
  init : word [] = fun _ => 0
  width : ∀ r, Live T r → T.len r = n
  bound : ∀ r, Live T r → ∀ j < n, word r j < n
  flag : ∀ r, Live T r → ∀ h, h+1 < n →
    (T.flag r h = false ↔ word r (h+1)+1 < n)
  stop : ∀ r h, Live T r → h < n →
    (T.stop r ⟨true,h⟩ ↔ ¬ ∃ i, Digits.Pivot n (word r) h i)
  no : ∀ r h, Live T r → 0 < h → h < n →
    word (r ++ [⟨false,h⟩]) = Digits.clear (word r) (h-1)
  yes : ∀ r h i, Live T r → h < n → Digits.Pivot n (word r) h i →
    word (r ++ [⟨true,h⟩]) = Digits.inc (word r) i
  matching : ∀ r e, Live T r → Valid T r e → ¬ T.stop r e →
    ∀ j < n, T.top r j = T.bot (r ++ [e]) j

end Cost.Row
