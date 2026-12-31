import Cost.Last
import Cost.PrefixWitness
import Cost.Boundary

/-! Decision on scoped matrix syntax, with independently chosen block
lengths (including zero). Quantification is over arbitrary assignments.
The threshold precedes even the outermost block. -/
namespace Cost.Syntax
open Index Index.Factor
open Cost.Prefix

def factory : Factory := fun A view lift hit => witnessTest A view lift hit

namespace Last
variable {l : Nat} {U V : Type} [DecidableEq U]
  (us : Listing U) (blank : U) (look : Fin l → U → V → Bool) (p : Matrix V)

def result := compile us blank look factory p

theorem lastBlock :
    let C := result us blank look p
    (∀ a b, a ≤ b → C.correction a ≤ C.correction b) ∧
    (∀ t b, (∀ x, p.eval b (values look t x)) → C.machine.low t b) ∧
    (∀ t b, C.machine.low t b → ∀ x, p.eval (C.correction b) (values look t x)) := by
  let C := result us blank look p
  exact ⟨C.correction_mono,fun t b h => C.exact_to_low t b ((compile_iff ..).mpr h),
    fun t b h => (compile_iff ..).mp (C.low_to_corrected t b h)⟩

end Last

namespace Four

abbrev Names (x y z u : Nat) := Fin x ⊕ Fin y ⊕ Fin z ⊕ Fin u
abbrev Block (n : Nat) := Fin n → Bool
abbrev Sets (n : Nat) := Addr → Block n
def letters (n : Nat) : Listing (Block n) := .arr n .bool
local instance {n : Nat} : DecidableEq (Block n) := Listing.decFunc (.fin _)

variable {x y z u : Nat} (p : Matrix (Names x y z u))

def combine (X : Block x) (Y : Block y) (Z : Block z) (U : Block u) : Names x y z u → Bool :=
  Sum.elim X (Sum.elim Y (Sum.elim Z U))

def holds :=
  ∃ (b : Nat) (X : Sets x), ∀ Y : Sets y, ∃ Z : Sets z, ∀ U : Sets u,
    p.eval b (fun v => combine (X v) (Y v) (Z v) (U v))

def two (x y : Nat) := (letters x).prod (letters y)
def three (x y z : Nat) := (two x y).prod (letters z)

def xy (x y : Nat) (i : (letters x).Id) (Y : Block y) :=
  (two x y).code ((letters x).read i,Y)

def xyz (x y z : Nat) (i : (two x y).Id) (Z : Block z) :=
  (three x y z).code ((two x y).read i,Z)

def lookup (x y z u : Nat) (i : (three x y z).Id) (U : Block u) : Names x y z u → Bool :=
  let v := (three x y z).read i
  combine v.1.1 v.1.2 v.2 U

def last := Last.result (letters u) (fun _ => false) (lookup x y z u) p

def solve : Bool := decideOuter (letters y) (letters z) (xy x y) (xyz x y z) (last p).machine

theorem truth (t : InputTree (letters x).elems.length) (Y : Sets y) (Z : Sets z) (b : Nat) :
    (last p).holds (join (xyz x y z) (join (xy x y) t Y) Z) b ↔
      ∀ U : Sets u, p.eval b (fun v => combine ((letters x).read (t v)) (Y v) (Z v) (U v)) := by
  rw [last,Last.result,Last.compile_iff]
  apply forall_congr'; intro U; apply iff_of_eq; apply congrArg (fun v => p.eval b v); funext a
  simp only [Last.values,lookup,join,xyz,xy,Listing.read_code]

theorem solve_iff : solve p = true ↔ holds p := by
  let C := last p
  have yes : Uniform C.holds C.machine.low := fun b => ⟨b,fun t => C.exact_to_low t b⟩
  have no : Uniform C.machine.low C.holds :=
    fun b => ⟨C.correction b,fun t => C.low_to_corrected t b⟩
  have eq := boundary (letters y) (letters z) (xy x y) (xyz x y z) C.machine yes no
  refine eq.trans ?_
  constructor
  · rintro ⟨b,t,h⟩
    refine ⟨b,fun v => (letters x).read (t v),fun Y => ?_⟩
    obtain ⟨Z,hZ⟩ := h Y
    exact ⟨Z,(truth p t Y Z b).mp hZ⟩
  · rintro ⟨b,X,h⟩
    obtain ⟨t,ht⟩ := Classical.axiomOfChoice (fun v => (letters x).onto (X v))
    refine ⟨b,t,fun Y => ?_⟩
    obtain ⟨Z,hZ⟩ := h Y
    exact ⟨Z,(truth p t Y Z b).mpr (by simp only [ht]; exact hZ)⟩

end Four
end Cost.Syntax
