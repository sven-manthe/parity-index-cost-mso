import Cost.PrefixClasses
import Cost.ProjectionConclusion

/-! Strictness on scoped formulas. Even agreement restricted to
one-hot encodings of regular inputs would give a representative. -/
namespace Cost.Computation
open Index Index.Factor Syntax Syntax.Four Projection Projection.Code
open Reverse (oneHot)

variable {l w : Nat}

def Agrees (p q : Formula Empty l) :=
  (∀ b, ∃ k, ∀ t, (∃ n, Generated t n) → sat p b (oneHot t) → sat q k (oneHot t)) ∧
  (∀ k, ∃ b, ∀ t, (∃ n, Generated t n) → sat q k (oneHot t) → sat p b (oneHot t))

theorem Equivalent.agrees {p q : Formula Empty l} (h : Equivalent p q) : Agrees p q := by
  constructor
  · intro b
    obtain ⟨k,g⟩ := h.1 b
    exact ⟨k,fun t _ => g (oneHot t)⟩
  · intro k
    obtain ⟨b,g⟩ := h.2 k
    exact ⟨b,fun t _ => g (oneHot t)⟩

private def send (i : Fin l) (_ : Bool) := encode (fun j => decide (i = j))

private theorem reads (t : InputTree l) (y : Addr → Bool) :
    tracks (join send t y) = oneHot t :=
  tracks_encode (oneHot t)

theorem asB (q : Formula Empty l) (ord : Blocks.InOrder [true,false] q) :
    ∃ B : BTree l, (∀ t b, sat q b (oneHot t) → B.low t b) ∧
      ∀ b, ∃ k, ∀ t, B.low t b → sat q k (oneHot t) := by
  obtain ⟨z,a,rfl,u,r,rfl,h⟩ := ord
  let m := blockMat 0 z u r
  let B := (last m).machine.infimum (letters z)
    (fun i Z => xyz l 0 z (xy l 0 i (fun _ => false)) Z)
  obtain ⟨up,down⟩ := EA_to_B (x := l) (z := z) (u := u) r h
  refine ⟨B.infimum Listing.bool send,?_,fun b => ⟨(last m).correction b,?_⟩⟩
  · intro t b g
    apply (B.infimum_iff ..).mpr
    exact ⟨fun _ => false,up _ _ (by rw [← reads t (fun _ => false)] at g; exact g)⟩
  · intro t g
    obtain ⟨y,hy⟩ := (B.infimum_iff ..).mp g
    have low := down _ _ hy
    rw [← reads t y]
    exact low

theorem asS (q : Formula Empty l) (ord : Blocks.InOrder [false,true,false] q) :
    ∃ S : STree l, (∀ b, ∃ k, ∀ t, sat q b (oneHot t) → ¬ S.high t k) ∧
      ∀ k, ∃ b, ∀ t, ¬ S.high t k → sat q b (oneHot t) := by
  obtain ⟨y,a,rfl,z,c,rfl,u,r,rfl,h⟩ := ord
  let m := blockMat y z u r
  let S := machineS m
  have up := sat_to_S (x := l) (y := y) (z := z) (u := u) (r := r) h
  have down := S_to_sat (x := l) (y := y) (z := z) (u := u) (r := r) h
  refine ⟨supremum S Listing.bool send,fun b => ⟨toS m b,?_⟩,fun k => ⟨corrected m k,?_⟩⟩
  · intro t g big
    obtain ⟨a,ha⟩ := (supremum_iff ..).mp big
    rw [← reads t a] at g
    exact up _ _ g ha
  · intro t small
    rw [← reads t (fun _ => false)]
    exact down _ _ (fun h => small ((supremum_iff ..).mpr ⟨_,h⟩))

def pairTest (X : Block (l+1)) (i : (pairLetters l).Id) :=
  (List.finRange l).any fun j => X j.succ && decide (bit j (X 0) = i)

def projectionFormula (F : Source l w) : Formula Empty l :=
  .ex (Reverse.sFormula F.machine pairTest)

theorem projectionFormula_iff (F : Source l w) (t : InputTree l) (b : Nat) :
    sat (projectionFormula F) b (oneHot t) ↔ F.project t b := by
  rw [sat,projectionFormula,Formula.eval,Source.project]
  apply exists_congr
  intro X
  let Z : Sets (l+1) := fun v => Fin.cases (X v) (oneHot t v)
  have codes : Reverse.Codes pairTest Z (paired t X) := by
    intro v i
    simp [pairTest,Z,oneHot,List.mem_finRange,paired,bit]
    exact decide_eq_true_iff
  have e : Syntax.push (env (oneHot t)) X = env Z := by
    funext v i
    cases i with
    | inl a => exact nomatch a
    | inr j => cases j using Fin.cases <;> simp [env,variableIndex,Z,Syntax.push,Syntax.extend]
  rw [e]
  exact Reverse.sFormula_iff _ _ codes b

theorem oneHot_iff (S : STree l) (t : InputTree l) (b : Nat) :
    sat (Reverse.sFormula S (fun x i => x i)) b (oneHot t) ↔ ¬ S.high t b :=
  Reverse.sFormula_iff S _ (Reverse.oneHot_codes t) b

def Separates (a c : List Bool) :=
  ∃ (j : Nat) (p : Formula Empty j), Blocks.InOrder a p ∧
    ∀ q, Blocks.InOrder c q → ¬ Agrees p q

private theorem first (S : STree l)
    (no : ∀ B : BTree l,
      (∀ k, ∃ b, ∀ t, (∃ n, Generated t n) → ¬ S.high t k → B.low t b) →
      (∀ b, ∃ k, ∀ t, (∃ n, Generated t n) → B.low t b → ¬ S.high t k) → False) :
    Separates [false,true] [true,false] := by
  refine ⟨_,Reverse.sFormula S (fun x i => x i),Reverse.sFormula_order ..,?_⟩
  rintro q ord ⟨u,d⟩
  obtain ⟨B,up,down⟩ := asB q ord
  apply no B
  · intro k
    obtain ⟨b,hb⟩ := u k
    exact ⟨b,fun t reg low => up t b (hb t reg
      ((oneHot_iff S t k).mpr low))⟩
  · intro b
    obtain ⟨k,hk⟩ := down b
    obtain ⟨i,hi⟩ := d k
    exact ⟨i,fun t reg low => (oneHot_iff S t i).mp (hi t reg (hk t low))⟩

theorem separates_both (F : Source l w) (h : ProjectionProperties F) :
    Separates [false,true] [true,false] ∧ Separates [true,false,true] [false,true,false] := by
  constructor
  · exact first F.machine (fun B u d => h.strictness B ⟨u,d⟩)
  · refine ⟨l,projectionFormula F,⟨1,Reverse.sFormula F.machine pairTest,rfl,Reverse.sFormula_order F.machine pairTest⟩,?_⟩
    rintro q ord ⟨u,d⟩
    obtain ⟨S,up,down⟩ := asS q ord
    apply h.nonrepresentation S
    constructor
    · intro k
      obtain ⟨b,hb⟩ := u k
      obtain ⟨j,hj⟩ := up b
      exact ⟨j,fun t reg low => hj _ (hb _ reg ((projectionFormula_iff F t k).mpr low))⟩
    · intro j
      obtain ⟨b,hb⟩ := down j
      obtain ⟨k,hk⟩ := d b
      exact ⟨k,fun t reg low => (projectionFormula_iff F t k).mp (hk _ reg (hb _ low))⟩

theorem prefix_strictness :
    Separates [false,true] [true,false] ∧ Separates [true,false,true] [false,true,false] := by
  obtain ⟨_,_,_,h⟩ := projection_and_strictness
  exact separates_both _ h

end Cost.Computation
