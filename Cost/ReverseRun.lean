import Cost.ReverseSites
import Cost.SepAccept
import Cost.SepBad

/-! Ordinary MSO on a cell labelling of the tree. Each cell determines
the whole move. A branch reads the priority of the incoming edge at
each non-root node. -/
namespace Cost.Reverse
open Index Index.Factor
open Cost.Syntax Cost.Generic
open Cost.Sep (checkAt checkAt_iff parity parity_iff)

structure Rules (A C : Type) where
  init : A → Bool
  step : A → Bool → A → Bool
  color : A → Bool → Nat
  action : A → Bool → C → SOp

namespace Rules
variable {A C V : Type} {n : Nat} (R : Rules A C)

def Valid (w : Addr → A) :=
  R.init (w []) = true ∧ (∀ x d, R.step (w x) d (w (x++[d])) = true) ∧
  ∀ δ : Word.Ray, MaxEven (fun i => R.color (w (Odd.pref δ i)) (δ i))

def op (w : Addr → A) (c : C) (x : Addr) (d : Bool) := R.action (w x) d c

/-- At the last node of the segment one may inspect the value
unconditionally (B), or only just before an actual check (S). -/
def inspect (onlyChecks : Bool) (a : A) (c : C) :=
  onlyChecks = false ∨ ∃ d, R.action a d c = .checkReset

def Witness (onlyChecks : Bool) (w : Addr → A) (U : Addr → Bool) :=
  ∃ c y, R.inspect onlyChecks (w y) c ∧ ∀ x, U x = true ↔ Site (R.op w c) x y

theorem witness_iff (onlyChecks : Bool) (w : Addr → A) (b : Nat) :
    (∃ U, R.Witness onlyChecks w U ∧ AtMost (fun x => U x = true) b) ↔
      ∃ c y, R.inspect onlyChecks (w y) c ∧ value (R.op w c) y ≤ b := by
  constructor
  · rintro ⟨U,⟨c,y,test,h⟩,le⟩
    exact ⟨c,y,test,(counted _ h).mp le⟩
  · rintro ⟨c,y,test,le⟩
    let U x := decide (x ∈ sites (R.op w c) y)
    have h (x) : U x = true ↔ Site (R.op w c) x y := by simp [U,mem_sites]
    exact ⟨U,⟨c,y,test,h⟩,(counted _ h).mpr le⟩

theorem all_iff (w : Addr → A) (b : Nat) :
    (∀ U, R.Witness false w U → AtMost (fun x => U x = true) b) ↔
      ∀ c y, value (R.op w c) y ≤ b := by
  constructor
  · intro test c y
    let U x := decide (x ∈ sites (R.op w c) y)
    have h (x) : U x = true ↔ Site (R.op w c) x y := by simp [U,mem_sites]
    exact (counted _ h).mp (test U ⟨c,y,.inl rfl,h⟩)
  · rintro le U ⟨c,y,_,h⟩
    exact (counted _ h).mpr (le c y)

variable (ls : Listing A) (test : ∀ {n}, Fin n → A → FO V n)

def arc : Option (A × Bool) → Nat
  | none => 0
  | some (a,d) => R.color a d

def via (w : Addr → A) := incoming none (fun x d => some (w x,d))

def fromParent (i : Fin n) : Option (A × Bool) → FO V n
  | none => .root i
  | some (a,d) => .ex (.conj (.child 0 d i.succ) (test 0 a))

def validF : MSO V 0 :=
  .conj ((FO.ex (.conj (.root 0) (checkAt ls test 0 R.init))).conj
    (FO.all (FO.some ls.elems fun a => (test 0 a).conj
      (FO.every Listing.bool.elems fun d => .ex (.conj (.child (Fin.succ 0) d 0)
        (checkAt ls test 0 (R.step a d))))))).compile
    (parity (ls.prod .bool).option R.arc (fromParent test))

def incomingF (i : Fin n) (c : C) (p : SOp → Bool) : FO V n :=
  checkAt (ls.prod .bool).option (fromParent test) i (fun
    | none => p .hold
    | some (a,d) => p (R.action a d c))

def isReset (o : SOp) := decide (o = .clear ∨ o = .checkReset)
def isCheck (o : SOp) := decide (o = .checkReset)

theorem isReset_iff (o : SOp) : isReset o = true ↔ resets o := decide_eq_true_iff
theorem isCheck_iff (o : SOp) : isCheck o = true ↔ o = .checkReset := decide_eq_true_iff

def siteF (x y : Fin n) (c : C) : FO V n :=
  (FO.ancestor x y).conj
    ((R.incomingF ls test x c (fun o => decide (o = .increment))).conj
      (FO.all ((FO.strict x.succ 0).implies ((FO.ancestor 0 y.succ).implies
        (R.incomingF ls test 0 c isReset).neg))))

def inspectF (onlyChecks : Bool) (c : C) : FO V 1 :=
  (truth (!onlyChecks)).disj (FO.some Listing.bool.elems fun d =>
    checkAt ls test 0 (fun a => isCheck (R.action a d c)))

def witnessF (cs : Listing C) (mark : V) (onlyChecks : Bool) : FO V 0 :=
  FO.some cs.elems fun c => .ex (.conj (R.inspectF ls test onlyChecks c)
    (FO.all (let x := FO.member 0 mark
             let p := R.siteF ls test 0 (Fin.succ 0) c
             (x.implies p).conj (p.implies x))))

variable (s : Addr → V → Bool) (w : Addr → A)
  (good : ∀ n (r : Fin n → Addr) i a, (test i a).eval s r ↔ w (r i) = a)

include good

theorem fromParent_iff (n : Nat) (r : Fin n → Addr) (i : Fin n) (a : Option (A × Bool)) :
    (fromParent test i a).eval s r ↔ via w (r i) = a := by
  cases a with
  | none =>
    change r i = [] ↔ _
    generalize r i = u
    induction u using Labeling.snocInd with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | snoc u d _ => simp [via]
  | some x =>
    obtain ⟨a,d⟩ := x
    simp only [fromParent,FO.eval,Fin.cases_zero,Fin.cases_succ,good]
    constructor
    · rintro ⟨u,h,rfl⟩
      rw [← h,via,incoming_child]
    · generalize r i = u
      induction u using Labeling.snocInd with
      | nil => intro h; contradiction
      | snoc u e _ =>
        simp only [via,incoming_child,Option.some.injEq,Prod.mk.injEq]
        rintro ⟨rfl,rfl⟩
        exact ⟨u,rfl,rfl⟩

theorem validF_iff : (R.validF ls test).eval (Formula.env ∘ s) ↔ R.Valid w := by
  simp only [validF,MSO.eval,closedFO_iff,FO.eval,FO.eval_all,FO.eval_some,FO.eval_every,
    Listing.covers,true_and,true_implies,checkAt_iff ls test s w good,good,
    Fin.cases_zero,Fin.cases_succ,exists_eq_left,exists_eq_left',
    parity_iff _ _ _ _ (via w) (fromParent_iff test s w good),Valid,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro δ
  rw [← Prefix.maxEven_succ]
  simp only [via,Odd.pref_succ,incoming_child,arc]

theorem incomingF_iff (i : Fin n) (c : C) (p : SOp → Bool) (r : Fin n → Addr) :
    (R.incomingF ls test i c p).eval s r ↔ p (incoming .hold (R.op w c) (r i)) = true := by
  rw [incomingF,checkAt_iff _ _ _ _ (fromParent_iff test s w good)]
  generalize r i = u
  induction u using Labeling.snocInd with
  | nil => exact Iff.rfl
  | snoc u d _ => simp only [via,incoming_child,op]

theorem siteF_iff (x y : Fin n) (c : C) (r : Fin n → Addr) :
    (R.siteF ls test x y c).eval s r ↔ Site (R.op w c) (r x) (r y) := by
  simp only [siteF,FO.eval,FO.eval_all,FO.eval_implies,FO.eval_strict,
    R.incomingF_iff ls test s w good,Fin.cases_zero,Fin.cases_succ,decide_eq_true_eq,
    Site,isReset_iff]

theorem witnessF_iff (cs : Listing C) (mark : V) (onlyChecks : Bool) :
    (R.witnessF ls test cs mark onlyChecks).eval s Fin.elim0 ↔
      R.Witness onlyChecks w (fun x => s x mark) := by
  simp only [witnessF,inspectF,FO.eval,FO.eval_all,FO.eval_some,Listing.covers,true_and,
    FO.eval_implies,truth_iff,Bool.not_eq_true',checkAt_iff ls test s w good,
    R.siteF_iff ls test s w good,Fin.cases_zero,Fin.cases_succ,isCheck_iff,
    Witness,inspect,iff_iff_implies_and_implies]

end Rules
end Cost.Reverse
