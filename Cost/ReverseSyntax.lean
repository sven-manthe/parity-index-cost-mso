import Cost.ReverseRun
import Cost.GenericSentence
import Cost.PilotSyntax

/-! Scoped formulas with arbitrary free tracks. The outer block names a
single state and whole move at each address by its index in a listing.
An index, rather than a test for equality of moves, suffices even for
carriers with no supplied equality test. The inner block contains just
one set, used by a single positive size atom. -/
namespace Cost.Reverse
open Index Index.Factor
open Cost.Syntax Cost.Generic

variable {k l m : Nat} {A C : Type}

def Codes (P : Four.Block k → Fin l → Bool) (X : Four.Sets k) (t : InputTree l) :=
  ∀ u a, P (X u) a = true ↔ t u = a

def oneHot (t : InputTree l) : Four.Sets l := fun u a => decide (t u = a)

theorem oneHot_codes (t : InputTree l) : Codes (fun x a => x a) (oneHot t) t :=
  fun _ _ => decide_eq_true_iff

namespace Layout
abbrev Vars (k m : Nat) := Fin k ⊕ Fin m ⊕ Unit
def label (j : Fin m) : Vars k m := .inr (.inl j)
def mark : Vars k m := .inr (.inr ())

def tracks (X : Four.Sets k) (D : Four.Sets m) (U : Addr → Bool) : Addr → Vars k m → Bool :=
  fun u => Sum.elim (X u) (Sum.elim (D u) (fun _ => U u))

def test (P : Four.Block k → Fin l → Bool) {n : Nat}
    (i : Fin n) (a : Fin l × Fin m) : FO (Vars k m) n :=
  .conj (FO.some (Four.letters k).elems fun x =>
    (bits i Sum.inl x).conj (truth (P x a.1))) (.member i (label a.2))

def guardF : MSO (Vars k m) 0 :=
  (Sep.guardF (Listing.fin m) label).compile

def coord : Vars k m → Fin (k+m+1)
  | .inl i => (Coordinates.old m i).succ
  | .inr (.inl i) => (Coordinates.fresh i).succ
  | .inr (.inr _) => 0

def ordinary (p : MSO (Vars k m) 0) : Formula Empty (k+m+1) :=
  .plain (Blocks.change p (Sum.elim (fun v => .inr (coord v)) Fin.elim0))

def Code (D : Four.Sets m) (a : Addr → Fin m) := ∀ u i, D u i = true ↔ a u = i

variable (X : Four.Sets k) (D : Four.Sets m) (U : Addr → Bool)

theorem guardF_iff : guardF.eval (Formula.env ∘ tracks X D U) ↔ ∃ a, Code D a :=
  (closedFO_iff ..).trans (Sep.guardF_iff ..)

theorem test_iff {P : Four.Block k → Fin l → Bool} {t : InputTree l}
    {a : Addr → Fin m} (ht : Codes P X t) (ha : Code D a)
    (n : Nat) (r : Fin n → Addr) (i : Fin n) (z : Fin l × Fin m) :
    (test P i z).eval (tracks X D U) r ↔ (t (r i),a (r i)) = z := by
  simp only [test,FO.eval,FO.eval_some,Listing.covers,true_and,bits_iff,truth_iff,
    tracks,Sum.elim_inl,label,Sum.elim_inr,exists_eq_left',Prod.ext_iff]
  exact and_congr (ht _ _) (ha _ _)

theorem ordinary_iff (p : MSO (Vars k m) 0) (b : Nat) :
    (ordinary p).eval b (push (Blocks.add (Computation.env X) D) U) ↔
      p.eval (Formula.env ∘ tracks X D U) := by
  rw [ordinary,Formula.eval,Blocks.change_iff]
  apply iff_of_eq
  congr 1
  let f : Var Empty k → Vars k m := Sum.elim Empty.elim .inl
  have eq : (fun u => tracks X D U u ∘ Blocks.append f label) = Blocks.add (Computation.env X) D := by
    rw [Blocks.append_spec]
    have start : (fun u => tracks X D U u ∘ f) = Computation.env X := by
      funext u i
      cases i with
      | inl v => exact Empty.elim v
      | inr i => rfl
    rw [start]
    rfl
  rw [← eq]
  funext u i
  rcases i with (i|i|i)|i
  · exact congrArg (tracks X D U u) (Coordinates.append_old f label i)
  · exact congrArg (tracks X D U u) (Coordinates.append_fresh f label i)
  · rfl
  · exact Fin.elim0 i

end Layout

namespace Rules
open Layout
variable (R : Rules (Fin l × A) C) (ls : Listing A) (cs : Listing C)
  (P : Four.Block k → Fin l → Bool)

def decode (ls : Listing A) (z : Fin l × ls.Id) := (z.1,ls.read z.2)

def indexed : Rules (Fin l × ls.Id) C where
  init z := R.init (decode ls z)
  step z d w := R.step (decode ls z) d (decode ls w)
  color z := R.color (decode ls z)
  action z := R.action (decode ls z)

def run : MSO (Vars k ls.elems.length) 0 :=
  guardF.conj ((R.indexed ls).validF (.prod (.fin _) (.fin _)) (test P))

def sitesF (checks : Bool) : MSO (Vars k ls.elems.length) 0 :=
  ((R.indexed ls).witnessF (.prod (.fin _) (.fin _)) (test P) cs mark checks).compile

def bF : Formula Empty k :=
  Blocks.wrap true ls.elems.length (.all
    (.conj (ordinary (R.run ls P))
      (.disj (ordinary (R.sitesF ls cs P false).neg) (.size (.inr 0)))))

def sF : Formula Empty k :=
  Blocks.wrap false ls.elems.length (.ex
    (.disj (ordinary (R.run ls P).neg)
      (.conj (ordinary (R.sitesF ls cs P true)) (.size (.inr 0)))))

theorem bF_order : Blocks.InOrder [true,false] (R.bF ls cs P) :=
  ⟨ls.elems.length,_,rfl,1,_,rfl,rfl⟩

theorem sF_order : Blocks.InOrder [false,true] (R.sF ls cs P) :=
  ⟨ls.elems.length,_,rfl,1,_,rfl,rfl⟩

def paint (t : InputTree l) (ρ : Addr → A) := fun x => (t x,ρ x)

variable {ls P} {X : Four.Sets k} {t : InputTree l} {D : Four.Sets ls.elems.length}
  {a : Addr → ls.Id} (ht : Codes P X t) (ha : Code D a)

include ht ha in
theorem run_iff (U : Addr → Bool) :
    (R.run ls P).eval (Formula.env ∘ tracks X D U) ↔ R.Valid (paint t (ls.read ∘ a)) := by
  rw [run,MSO.eval,guardF_iff,and_iff_right ⟨a,ha⟩,
    validF_iff _ _ _ _ (paint t a) (test_iff X D U ht ha)]
  rfl

include ht ha in
theorem sitesF_iff (U : Addr → Bool) (checks : Bool) :
    (R.sitesF ls cs P checks).eval (Formula.env ∘ tracks X D U) ↔
      R.Witness checks (paint t (ls.read ∘ a)) U := by
  rw [sitesF,closedFO_iff,witnessF_iff _ _ _ _ (paint t a) (test_iff X D U ht ha)]
  rfl

theorem encode (ls : Listing A) (ρ : Addr → A) :
    ∃ (D : Four.Sets ls.elems.length) (a : Addr → ls.Id), Code D a ∧ ls.read ∘ a = ρ := by
  obtain ⟨a,h⟩ := Classical.axiomOfChoice fun u => ls.onto (ρ u)
  exact ⟨fun u i => decide (a u = i),a,fun _ _ => decide_eq_true_iff,funext h⟩

variable (ls P)
include ht

theorem bF_iff (b : Nat) :
    (R.bF ls cs P).eval b (Computation.env X) ↔
      ∃ ρ : Addr → A, R.Valid (paint t ρ) ∧ ∀ c y, value (R.op (paint t ρ) c) y ≤ b := by
  rw [bF,Blocks.some_iff]
  simp only [Formula.eval,Layout.ordinary_iff,MSO.eval,← atMost_iff,
    Classical.or_iff_not_imp_left,Classical.not_not]
  constructor
  · rintro ⟨D,h⟩
    let Z : Addr → Bool := fun _ => false
    have g := (h Z).1.1
    rw [guardF_iff] at g
    obtain ⟨a,ha⟩ := g
    exact ⟨_,(R.run_iff (ls := ls) ht ha Z).mp (h Z).1,(R.all_iff ..).mp
      (fun U hu => (h U).2 ((R.sitesF_iff cs (ls := ls) ht ha U false).mpr hu))⟩
  · rintro ⟨ρ,valid,low⟩
    obtain ⟨D,a,ha,rfl⟩ := encode ls ρ
    exact ⟨D,fun U => ⟨(R.run_iff (ls := ls) ht ha U).mpr valid,fun h => (R.all_iff ..).mpr low U
      ((R.sitesF_iff cs (ls := ls) ht ha U false).mp h)⟩⟩

theorem sF_iff (b : Nat) :
    (R.sF ls cs P).eval b (Computation.env X) ↔
      ∀ ρ : Addr → A, R.Valid (paint t ρ) →
        ∃ c y, R.inspect true (paint t ρ y) c ∧ value (R.op (paint t ρ) c) y ≤ b := by
  rw [sF,Blocks.every_iff]
  simp only [Formula.eval,Layout.ordinary_iff,MSO.eval,← atMost_iff,
    Classical.or_iff_not_imp_left,Classical.not_not]
  constructor
  · intro h ρ valid
    obtain ⟨D,a,ha,rfl⟩ := encode ls ρ
    obtain ⟨U,hu⟩ := h D
    obtain ⟨w,le⟩ := hu ((R.run_iff (ls := ls) ht ha U).mpr valid)
    exact (R.witness_iff ..).mp ⟨U,(R.sitesF_iff cs (ls := ls) ht ha U true).mp w,le⟩
  · intro h D
    by_cases g : ∃ a, Code D a
    · obtain ⟨a,ha⟩ := g
      by_cases ok : R.Valid (paint t (ls.read ∘ a))
      · obtain ⟨U,w,le⟩ := (R.witness_iff ..).mpr (h _ ok)
        exact ⟨U,fun _ => ⟨(R.sitesF_iff cs (ls := ls) ht ha U true).mpr w,le⟩⟩
      · exact ⟨fun _ => false,fun run => (ok ((R.run_iff (ls := ls) ht ha _).mp run)).elim⟩
    · exact ⟨fun _ => false,fun run => (g ((guardF_iff ..).mp run.1)).elim⟩

end Rules
end Cost.Reverse
