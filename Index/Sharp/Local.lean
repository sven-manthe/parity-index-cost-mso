import Index.Sharp.Layer
import Index.Sharp.Extend
import Index.Sharp.Uniform
import Index.Sharp.USignal

/-! Relate the finite control at a layer to its unbounded proof record.
Checked emissions and ordinary rank drops have the same external interface. -/
namespace Index.Sharp.Block
open Layer
variable {X : Type} {A : Alg X} {r k h : Nat} {W : Mode A k}

noncomputable def ctrl (B : Block A r) : Mem A := (B.prod 0 B.n,B.mem)
def val (B : Block A r) (c : Key A) := B.cnt B.n c.1 c.2

@[simp] theorem ctrl_nil (A : Alg X) (r i : Nat) :
    (nil A r i).ctrl = blank A := by
  simp [ctrl,blank,funext_iff]

theorem nil_pending (W : Mode A k) (r i h : Nat) : W.Pending (nil A r i) h := by
  cases W with
  | cheap => intro a ha; simp at ha
  | real => exact ⟨fun _ ha => by simp at ha,fun _ _ _ => Nat.zero_le _⟩

variable (B : Block A r)

theorem summary (pend : W.Pending B h) :
    W.Good (B.cut 0) (B.cut B.n) (B.prod 0 B.n) (uniformBound A k h) := by
  cases W with
  | cheap => exact B.cover pend (Nat.zero_le _) (Nat.le_refl _)
  | real => exact B.uniform pend.1 pend.2 (Nat.zero_le _) (Nat.le_refl _)

section
variable (j : Nat) (y : A.M) (lt : B.cut B.n < j) (le : A.rank y ≤ r)
  (eq : A.rank (A.mul (B.prod 0 B.n) y) = r)

theorem push_ctrl : (B.push j y lt le eq).ctrl = update A B.ctrl y := by
  exact Prod.ext (B.push_full j y lt le eq) (funext (B.push_mem j y lt le eq))

theorem push_val (c : Key A) :
    (B.push j y lt le eq).val c = advance (tick A B.ctrl y c) (B.val c) := by
  simp only [val,push_n,push_cnt,ctrl,tick]
  split
  · rename_i h; erw [ite_eq_left h]; rfl
  · rename_i h; erw [ite_eq_right h]; rfl

theorem push_signal (P : A.M) :
    (B.push j y lt le eq).Signal P ↔ flag A P B.ctrl y = 1 := by
  simp only [Signal,push_n,push_returns,ctrl,flag,ret]
  cases e : (B.mem (A.mul (B.prod 0 B.n) y)).map (fun z => A.mul z y) with
  | none =>
    constructor
    · rintro ⟨_,x,⟨rfl,hx⟩,_⟩
      simp [e] at hx
    · simp
  | some x =>
    constructor
    · rintro ⟨_,v,⟨rfl,hv⟩,s⟩
      have := Option.some.inj (e.symm.trans hv)
      subst v
      simp [s]
    · intro s
      refine ⟨_,x,⟨rfl,e⟩,?_⟩
      simp at s
      apply Classical.byContradiction
      intro no
      erw [ite_eq_right no] at s
      contradiction

theorem push_each (F : Nat → Nat → A.M → Prop)
    (old : ∀ i, i < B.n → F (B.cut i) (B.cut (i+1)) (B.prod i (i+1)))
    (last : F (B.cut B.n) j y) :
    let T := B.push j y lt le eq
    ∀ i, i < T.n → F (T.cut i) (T.cut (i+1)) (T.prod i (i+1)) := by
  have pre := B.push_prefix j y lt le eq
  dsimp only
  intro i hi
  rw [push_n] at hi
  rw [← pre.cut (show i ≤ B.n by omega)]
  by_cases a : i < B.n
  · rw [← pre.cut a,← pre.prod (Nat.le_succ _) a]
    exact old i a
  obtain rfl : i = B.n := by omega
  rw [push_cut,push_token]
  exact last

end

variable {j : Nat} {y : A.M} {u : Key A → Bool}

theorem keep_eq (stay : emit A r B.ctrl y u = none) :
    A.rank (A.mul (B.prod 0 B.n) y) = r := by
  unfold emit at stay
  dsimp only at stay
  split at stay
  · assumption
  contradiction

theorem keep (pend : W.Pending B h)
    (lt : B.cut B.n < j) (le : A.rank y ≤ r) (g : W.Good (B.cut B.n) j y h)
    (stay : emit A r B.ctrl y u = none)
    (allow : W.Accepts True (u = press A k B.val)) :
    W.Pending (B.push j y lt le (B.keep_eq stay)) h := by
  have eq := B.keep_eq stay
  cases W with
  | cheap C => exact B.push_each j y lt le eq C.has pend g
  | real R =>
    change u = press A k B.val at allow
    subst u
    refine ⟨B.push_each j y lt le eq (fun i j x => R.ok i j x h) pend.1 g,?_⟩
    intro p x hx
    have old := pend.2 p x hx
    rw [push_n,push_cnt]
    split
    · rename_i hit
      obtain ⟨_,rfl,mem⟩ := hit
      have small : ¬k < B.cnt B.n (A.mul (B.prod 0 B.n) y) x := by
        intro big
        simp [emit,ret,ctrl,eq,mem,hx,press,val,big] at stay
      omega
    exact old

theorem checked (pend : W.Pending B h) (lt : B.cut B.n < j) (le : A.rank y ≤ r)
    (g : W.Good (B.cut B.n) j y h)
    (eq : A.rank (A.mul (B.prod 0 B.n) y) = r)
    {x : A.M} (re : ret A B.ctrl y = some x) (unst : A.sharp x ≠ x)
    (allow : W.Accepts (k < B.val (A.mul (B.prod 0 B.n) y,x)) True) :
    let p := A.mul (B.prod 0 B.n) y
    A.rank (A.mul p (A.sharp x)) < r ∧
      W.Good (B.cut 0) j (A.mul p (A.sharp x)) (Engine.emitBound A k h) := by
  let T := B.push j y lt le eq
  let p := A.mul (B.prod 0 B.n) y
  have pre := B.push_prefix j y lt le eq
  have returns : Returns T.prod T.n p x :=
    (B.push_returns j y lt le eq).mpr ⟨rfl,re⟩
  have ⟨i,pos,hi,pi,pn,ix,_⟩ := returns
  have idem := T.idem pos hi (Nat.le_refl _) pi pn
  have rk := T.rank_interval hi (Nat.le_refl _)
  have fix := T.fix (Nat.le_of_lt hi) (Nat.le_refl _) pi pn
  rw [ix] at idem rk fix
  refine ⟨Nat.lt_of_le_of_lt (A.rank_mul_right _ _) (by rw [← rk]; exact A.rank_sharp idem unst),?_⟩
  cases W with
  | cheap C =>
    have cov : T.Covered C := B.push_each j y lt le eq C.has pend g
    have large : k < T.cnt (T.n-1) p x := by
      change k < T.cnt B.n p x
      rw [← pre.cnt (Nat.le_refl B.n)]
      exact allow
    have hc := T.trim cov unst returns large
    rw [← pre.cut (Nat.zero_le B.n),show T.cut T.n = j from B.push_cut j y lt le eq] at hc
    exact hc
  | real R =>
    have h1 := B.uniform pend.1 pend.2 (Nat.zero_le _) (Nat.le_refl _)
    have h2 := B.le (Nat.zero_le  _) (Nat.le_refl B.n)
    exact R.trim (by omega) idem fix (R.join h2 (by omega) h1 g)


theorem emitted (pend : W.Pending B h) (lt : B.cut B.n < j) (le : A.rank y ≤ r)
    (g : W.Good (B.cut B.n) j y h) {z : A.M} {c : Option (Key A)}
    (e : emit A r B.ctrl y u = some (z,c))
    (allow : W.Accepts (∀ a, c = some a → k < B.val a) True) :
    A.rank z < r ∧ W.Good (B.cut 0) j z (Engine.emitBound A k h) := by
  unfold emit at e
  dsimp only at e
  split at e
  · rename_i eq
    split at e
    · contradiction
    · rename_i x re
      split at e
      · rename_i hu
        cases e
        exact B.checked pend lt le g eq re hu.1 (allow.imp (fun a => a _ rfl) id)
      contradiction
  · rename_i ne
    cases e
    have := Nat.le_trans (A.rank_mul_right B.ctrl.1 y) le
    exact ⟨by omega,(B.summary pend).join g (B.le (Nat.zero_le _) (Nat.le_refl _)) (by omega)⟩

end Index.Sharp.Block
