import Cost.Parse
import Cost.MachineFormulaComparison

/-! Regular implication tests on arbitrary input, cost, and domain
matrices. The decoding is shared with the sentence problem. -/
namespace Cost.Syntax.Parse
open Index Index.Factor
open Cost.Machine.Shape.Five
open External

def inner (f : FO) : Formula Empty 1 :=
  .ex (.all (.ex (.ex (.conj (.plain (Embed.ordinary f)) (.size (Embed.names .size))))))

def first (b : Bool) : Env Empty 1 := extend (Formula.blank []) b

theorem inner_iff (f : FO) (b : Nat) (T : Bits) :
    (inner f).eval b (fun u => first (T u)) ↔ Value f T b := by
  simp only [inner,Formula.eval,Embed.ordinary_iff,Value,atMost_iff]
  apply exists_congr
  intro X
  apply forall_congr'
  intro U
  apply exists_congr
  intro P
  apply exists_congr
  intro Z
  let t := push (push (push (push (push Formula.blank T) X) U) P) Z
  have same : (fun a u => t u (Embed.names a)) = assign T X U P Z := by
    funext a u
    cases a <;> rfl
  exact and_congr (iff_of_eq (congrArg (fun z => f.eval z (fun _ => [])) same)) Iff.rfl

def value (f : FO) (b : Nat) : Reg (fun T => Value f T b) :=
  ((inner f).compiler b first).congr (inner_iff f b)

def mask (x : Bool × Bool) : Env Empty 5 :=
  extend (extend (extend (extend (first x.1) x.2) x.2) x.2) x.2

def domain (D : FO) : Reg (Restricted D) := by
  refine (Reg.ex .bool ((Embed.ordinary D).compiler mask)).congr ?_
  intro T
  apply exists_congr
  intro X
  rw [Embed.ordinary_iff]
  have e : (fun a u => mask (T u,X u) (Embed.names a)) = assign T X X X X := by
    funext a u
    cases a <;> rfl
  rw [e]

def implication (F J D : FO) (b c : Nat) :=
  let failure := (domain D).and ((value J b).and (value F c).neg)
  !Prefix.inhabitedTree (failure.code Listing.bool.read)

theorem implication_iff (F J D : FO) (b c : Nat) :
    implication F J D b c = true ↔ ∀ T, Restricted D T → Value J T b → Value F T c := by
  let failure := (domain D).and ((value J b).and (value F c).neg)
  rw [implication,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Prefix.inhabitedTree_iff]
  constructor
  · intro no T ok yes
    apply Classical.byContradiction
    intro bad
    exact no ⟨fun u => Listing.bool.code (T u),
      (failure.iff _ _).mpr (by simp only [Listing.read_code]; exact ⟨ok,yes,bad⟩)⟩
  · rintro h ⟨t,fail⟩
    obtain ⟨ok,yes,no⟩ := (failure.iff _ t).mp fail
    exact no (h _ ok yes)

def testDom (F J : FO) (z b c : Nat) :=
  valid z && implication F J (parse z) b c

def testBoth (F J : FO) (z b c : Nat) :=
  testDom F J z b c && testDom J F z b c

theorem Value.mono {F : FO} {T : Bits} {a b : Nat} (le : a ≤ b) (h : Value F T a) : Value F T b :=
  (inner_iff ..).mp (Formula.mono _ le _ ((inner_iff ..).mpr h))

end Cost.Syntax.Parse
