import Index.CostMachines
import Index.Lift

/-! Compile word moves into a single coherent move at each binary tree node. -/
namespace Index
open Factor

structure STree (l : Nat) where
  Q : Type
  M : Type
  C : Type
  states : Listing Q
  moves : Listing M
  counters : Listing C
  stateEq : DecidableEq Q
  start : Q
  legal : Q → Fin l → M → Bool → Bool
  next : Q → Fin l → M → Bool → Q
  priority : Q → Fin l → M → Bool → Nat
  action : Q → Fin l → M → Bool → C → SOp

namespace STree
variable {l : Nat} (T : STree l)

def rayState (t : InputTree l) (ρ : Addr → T.M) (δ : Word.Ray) : Nat → T.Q
  | 0 => T.start
  | i+1 => T.next (rayState t ρ δ i) (t (Odd.pref δ i)) (ρ (Odd.pref δ i)) (δ i)

def rayHigh (t : InputTree l) (ρ : Addr → T.M) (δ : Word.Ray) (k : Nat) :=
  let q := T.rayState t ρ δ
  let a := Odd.pref δ
  (∀ i, T.legal (q i) (t (a i)) (ρ (a i)) (δ i) = true) ∧
  MaxEven (fun i => T.priority (q i) (t (a i)) (ρ (a i)) (δ i)) ∧
  ∀ c i, T.action (q i) (t (a i)) (ρ (a i)) (δ i) c = .checkReset →
    k < sCount (fun j => T.action (q j) (t (a j)) (ρ (a j)) (δ j) c) i

def high (t : InputTree l) (k : Nat) :=
  ∃ ρ : Addr → T.M, ∀ δ, T.rayHigh t ρ δ k

end STree

variable (G : Game)
private abbrev LiftM (S : SWord (Word.Symbol G (Cost.size G))) :=
  Word.Row G (Cost.size G) × (S.Out × S.Out)

variable {G}

private def chooseDir {X : Type} (x : X × X) (d : Bool) : X :=
  if d then x.2 else x.1

private def liftSymbol (p : Fin G.states) (root : Bool) (a : Fin G.letters)
    (row : Word.Row G (Cost.size G)) (d : Bool) : Word.Symbol G (Cost.size G) :=
  ⟨a, fun q => root && (q == p), row, d⟩

def liftTree (G : Game) (p : Fin G.states) (S : SWord (Word.Symbol G (Cost.size G))) : STree G.letters where
  Q := Bool × Fin S.states
  M := LiftM G S
  C := Fin S.counters
  states := Listing.bool.prod (Listing.fin S.states)
  moves := (Listing.mk (Word.rows G (Cost.size G)) Word.mem_rows).prod
    ((Listing.fin S.moves).prod (Listing.fin S.moves))
  counters := Listing.fin S.counters
  stateEq := inferInstance
  start := (true,S.start)
  legal q a m d := Word.localTest a m.1 &&
    S.legal q.2 (liftSymbol p q.1 a m.1 d) (chooseDir m.2 d)
  next q a m d := (false,S.next q.2 (liftSymbol p q.1 a m.1 d) (chooseDir m.2 d))
  priority q a m d := S.priority q.2 (liftSymbol p q.1 a m.1 d) (chooseDir m.2 d)
  action q a m d c := S.action q.2 (liftSymbol p q.1 a m.1 d) (chooseDir m.2 d) c

variable (p : Fin G.states) (S : SWord (Word.Symbol G (Cost.size G))) (t : InputTree G.letters)
variable (ρ : Addr → LiftM G S)

variable {S}
private def liftTable : Table G (Cost.size G) := fun x => (ρ x.1).1 x.2
private def liftChoice (δ : Word.Ray) (i : Nat) : S.Out :=
  chooseDir (ρ (Odd.pref δ i)).2 (δ i)
private noncomputable def liftInput (δ : Word.Ray) :=
  Word.read t (fun x => x = ([],p)) (liftTable ρ) (Word.fromRoot δ)

variable (S)
private theorem liftSymbol_eq (δ : Word.Ray) (i : Nat) :
    liftSymbol p (i == 0) (t (Odd.pref δ i)) (ρ (Odd.pref δ i)).1 (δ i) =
      liftInput p t ρ δ i := by
  unfold liftSymbol liftInput Word.read liftTable
  change Word.Symbol.mk _ _ _ _ = Word.Symbol.mk _ _ _ _
  congr 1
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [Word.mask_true]
  have addr : Odd.pref δ i = [] ↔ i = 0 := by
    constructor
    · intro h
      simpa using congrArg List.length h
    · rintro rfl
      rfl
  simp [Word.fromRoot, Prod.mk.injEq, addr]

private theorem liftState_eq (δ : Word.Ray) (i : Nat) :
    (liftTree G p S).rayState t ρ δ i =
      (i == 0, S.state (liftInput p t ρ δ) (liftChoice ρ δ) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    erw [STree.rayState, ih]
    change (false, S.next _ (liftSymbol p (i == 0) _ _ _) _) = _
    rw [liftSymbol_eq]
    rfl

private theorem liftRay_iff (δ : Word.Ray) (k : Nat) :
    (liftTree G p S).rayHigh t ρ δ k ↔
      (∀ i, Word.localTest (t (Odd.pref δ i)) (ρ (Odd.pref δ i)).1 = true) ∧
      S.high (liftInput p t ρ δ) (liftChoice ρ δ) k := by
  dsimp only [STree.rayHigh, SWord.high]
  simp only [liftState_eq]
  simp only [liftTree, liftSymbol_eq, Bool.and_eq_true]
  change ((∀ i, _ ∧ S.legal _ _ (liftChoice ρ δ i) = true) ∧
    MaxEven (fun i => S.priority _ _ (liftChoice ρ δ i)) ∧ _) ↔ _
  constructor
  · rintro ⟨h, parity, checks⟩
    exact ⟨fun i => (h i).1,fun i => (h i).2,parity,checks⟩
  · rintro ⟨loc, leg, parity, checks⟩
    exact ⟨fun i => ⟨loc i,leg i⟩,parity,checks⟩

private theorem addr_ray (a : Addr) : ∃ δ : Word.Ray, Odd.pref δ a.length = a := by
  refine ⟨fun i => a[i]!,?_⟩
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [hj]

theorem liftTree_high (t : InputTree G.letters) (k : Nat) :
    (liftTree G p S).high t k ↔
      ¬ Cost.treeCap S.high t (fun x => x = ([],p)) k := by
  classical
  rw [Cost.treeCap, Classical.not_not]
  constructor
  · rintro ⟨ρ,good⟩
    refine ⟨liftTable ρ, (Word.legal_iff t _).2 ?_, ⟨fun a => chooseDir (ρ a).2,?_⟩⟩
    · intro a
      obtain ⟨δ,eq⟩ := addr_ray a
      have loc := ((liftRay_iff p S t ρ δ k).1 (good δ)).1 a.length
      rw [eq] at loc
      exact List.mem_filter.mpr ⟨Word.mem_rows _,loc⟩
    · intro δ
      exact ((liftRay_iff p S t ρ δ k).1 (good δ)).2
  · rintro ⟨T, leg, out, good⟩
    let ρ : Addr → LiftM G S := fun a => (Word.rowAt T a, (out a false,out a true))
    have same : liftTable ρ = T := by
      funext x i o
      cases x
      rfl
    refine ⟨ρ,fun δ => (liftRay_iff p S t ρ δ k).2 ⟨?_,?_⟩⟩
    · intro i
      exact (List.mem_filter.mp ((Word.legal_iff t T).1 leg (Odd.pref δ i))).2
    · have eq : liftChoice ρ δ = fun j => out (Odd.pref δ j) (δ j) := by
        funext j
        simp only [liftChoice, ρ, chooseDir]
        cases δ j <;> rfl
      simpa only [liftInput,same,eq] using good δ

end Index
