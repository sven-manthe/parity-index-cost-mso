import Cost.Syntax
import PilotBounds
import PilotObserverSize

/-! Uniform size bounds for the regular-language compiler. -/
namespace Cost.Size
open Index Index.Factor
open Pilot Pilot.Finite

private theorem powers {a b x y : Nat} (h : a ≤ b) (p : 0 < b) (k : x ≤ y) :
    a^x ≤ b^y :=
  Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right p k)

theorem comp_mono {l q h L Q H : Nat} (a : l ≤ L) (b : q ≤ Q) (c : h ≤ H) :
    comp l q h ≤ comp L Q H := by
  let m := matrices q h
  let M := matrices Q H
  have hm : m ≤ M := powers (Nat.le_refl _) (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul b (Nat.succ_le_succ c)) b)
  have mp : 0 < M := Nat.pow_pos (by decide : 0 < 2)
  have ctrl_le : ctrl m m ≤ ctrl M M :=
    powers (Nat.mul_le_mul hm (powers (Nat.succ_le_succ hm) (by omega) hm))
      (Nat.mul_pos mp (Nat.pow_pos (by omega))) hm
  have regs_le : regs m m ≤ regs M M :=
    Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm)
  have pow_le : (q*2+2)^regs m m ≤ (Q*2+2)^regs M M :=
    powers (by omega) (by omega) regs_le
  have nested {x y : Nat} (i : x ≤ y) (j : 0 < y) : (x^q) ≤ (y^Q) := powers i j b
  have lt1 : 0 < 2^Q := Nat.pow_pos (by decide : 0 < 2)
  have ls : Pilot.Finite.letters l q ≤ Pilot.Finite.letters L Q :=
    Nat.mul_le_mul a (Nat.mul_le_mul
      (nested (nested (nested (Nat.le_refl 2) (by decide)) lt1)
        (Nat.pow_pos lt1)) (Nat.le_refl 2))
  exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul ctrl_le pow_le) ls))
    (Nat.mul_le_mul_left 2 hm)

def step (n : Nat) : Nat :=
  (n+1) + 2*n + n*n + (n+1)^(n+1) + comp n n n

theorem step_mono {a b : Nat} (h : a ≤ b) : step a ≤ step b := by
  unfold step
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (by omega) (by omega)) (Nat.mul_le_mul h h))
      (powers (by omega) (by omega) (by omega)))
    (comp_mono h h h)

theorem succ_le_step (n : Nat) : n+1 ≤ step n := by unfold step; omega
theorem double_le_step (n : Nat) : 2*n ≤ step n := by unfold step; omega
theorem square_le_step (n : Nat) : n*n ≤ step n := by unfold step; omega
theorem pow_le_step (n : Nat) : n^n ≤ step n := by
  have h : n^n ≤ (n+1)^(n+1) := powers (by omega) (by omega) (by omega)
  unfold step
  omega

theorem comp_le_step {l q h n : Nat} (a : l ≤ n) (b : q ≤ n) (c : h ≤ n) :
    comp l q h ≤ step n :=
  Nat.le_trans (comp_mono a b c) (Nat.le_add_left ..)

def iter : Nat → Nat → Nat
  | 0,n => n
  | d+1,n => step (iter d n)

@[simp] theorem iter_zero (n : Nat) : iter 0 n = n := rfl
@[simp] theorem iter_succ (d n : Nat) : iter (d+1) n = step (iter d n) := rfl

theorem iter_height {a b : Nat} (h : a ≤ b) (n : Nat) : iter a n ≤ iter b n := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact Nat.le_refl _
  | succ b ih =>
    by_cases same : a = b+1
    · exact same ▸ Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (Nat.le_of_succ_le (succ_le_step _))

theorem iter_base (d : Nat) {a b : Nat} (h : a ≤ b) : iter d a ≤ iter d b := by
  induction d with
  | zero => exact h
  | succ d ih => exact step_mono ih

theorem iter_ge_base (d n : Nat) : n ≤ iter d n :=
  iter_height (Nat.zero_le d) n

theorem iter_ge_height (d n : Nat) : d ≤ iter d n := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih => exact Nat.le_trans (Nat.succ_le_succ ih) (succ_le_step _)

theorem iter_add (a b n : Nat) : iter (a+b) n = iter b (iter a n) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,iter_succ,iter_succ,ih]

theorem step_builds {X : Type u} {e : X → Store} {n : Nat} {f : X → Nat}
    (h : Builds e n f) : Builds e n (fun x => step (f x)) :=
  ((((h.succ.add ((constant 2).mul h)).add (h.mul h)).add (h.succ.pow h.succ)).add
    (comp_builds h h h))

theorem iter_builds {X : Type u} {e : X → Store} {n : Nat} {a b : X → Nat}
    (h : Builds e n a) (j : Builds e n b) : Builds e n (fun x => iter (a x) (b x)) :=
  recursion (fun x d => iter d (b x)) (fun _ z _ => step z) j
    (fun k _ => step_builds (acc e n k)) (fun _ _ => rfl) h

theorem iter_major {X : Type 1} {e : X → Store} {n : Nat} {a b : X → Nat}
    (h : Major e n a) (j : Major e n b) : Major e n (fun x => iter (a x) (b x)) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,j⟩ := j
  exact ⟨_,iter_builds hA hB,fun x => Nat.le_trans (iter_base _ (j x)) (iter_height (h x) _)⟩

variable {L J U : Type} {P Q : (Addr → L) → Prop}

structure Bounded (d : Nat) (r : Reg P) : Prop where
  bound : ∀ {l : Nat} (f : Fin l → L) {n : Nat}, l ≤ n → 0 < n →
    (r.code f).states ≤ iter d n ∧ ∀ q, (r.code f).priority q ≤ iter d n

namespace Bounded
variable {a b d : Nat} {r : Reg P} {s : Reg Q}

theorem weaken (h : Bounded a r) (le : a ≤ b) : Bounded b r := by
  constructor
  intro l f n ln np
  obtain ⟨st,pr⟩ := h.bound f ln np
  exact ⟨Nat.le_trans st (iter_height le _),fun q => Nat.le_trans (pr q) (iter_height le _)⟩

theorem congr (h : Bounded d r) (eq : ∀ t, P t ↔ Q t) : Bounded d (r.congr eq) := ⟨h.bound⟩

theorem map (h : Bounded d r) (f : J → L) : Bounded d (r.map f) :=
  ⟨fun {_l} g {n} le pos => h.bound (f ∘ g) (n := n) le pos⟩

theorem neg (h : Bounded d r) : Bounded (d+1) r.neg := by
  constructor
  intro l f n le pos
  obtain ⟨st,pr⟩ := h.bound f le pos
  have hc := comp_le_step (Nat.le_trans le (iter_ge_base ..)) st
    (Nat.le_refl (iter d n))
  exact ⟨Nat.le_trans (comp_le (r.code f) pr) hc,fun q => Nat.le_trans (comp_color (r.code f) pr q) hc⟩

theorem or (h : Bounded a r) (j : Bounded b s) : Bounded (a+b+1) (r.or s) := by
  constructor
  intro l f n le pos
  obtain ⟨st,pr⟩ := (h.weaken (by omega : a ≤ a+b)).bound f le pos
  obtain ⟨st',pr'⟩ := (j.weaken (by omega : b ≤ a+b)).bound f le pos
  have big := double_le_step (iter (a+b) n)
  refine ⟨?_,?_⟩
  · have zz := Nat.add_le_add st st'
    simpa [Reg.or,Reg.union,Reg.sum,Nat.two_mul] using Nat.le_trans zz (by simpa [Nat.two_mul] using big)
  · intro q
    change Reg.pr _ _ (Reg.sum _ _ |>.read q) ≤ _
    have below : iter (a+b) n ≤ iter (a+b+1) n := iter_height (by omega) _
    cases (Reg.sum (r.code f) (s.code f)).read q with
    | inl z => exact Nat.le_trans (pr z) below
    | inr z => exact Nat.le_trans (pr' z) below

theorem and (h : Bounded a r) (j : Bounded b s) : Bounded (a+b+4) (r.and s) := by
  simpa [Reg.and,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ((h.neg.or j.neg).neg.congr _)

theorem implies (h : Bounded a r) (j : Bounded b s) : Bounded (a+b+2) (r.implies s) := by
  simpa [Reg.implies,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (h.neg.or j).congr _

theorem equiv (h : Bounded a r) (j : Bounded b s) : Bounded (2*(a+b)+8) (r.equiv s) := by
  simpa [Reg.equiv,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.two_mul] using
    ((h.implies j).and (j.implies h)).congr _

theorem test (init : L → Bool) (rule : L → L → L → Bool) (pr : L → Nat)
    (le : ∀ l, pr l ≤ d) : Bounded d (Reg.test init rule pr) := by
  constructor
  intro l f n ln pn
  exact ⟨Nat.le_trans ln (iter_ge_base ..),fun q => Nat.le_trans (le (f q)) (iter_ge_height ..)⟩

theorem top (p : L → Prop) [DecidablePred p] : Bounded 0 (Reg.top p) :=
  (test _ _ _ (fun _ => Nat.le_refl _)).congr _

theorem all (p : L → Prop) [DecidablePred p] : Bounded 0 (Reg.all p) :=
  (test _ _ _ (fun _ => Nat.le_refl _)).congr _

theorem triple (p : L → L → L → Prop) [∀ x y, DecidablePred (p x y)] :
    Bounded 0 (Reg.triple p) :=
  (test _ _ _ (fun _ => Nat.le_refl _)).congr _

theorem edge (p : L → Bool → L → Prop) [∀ x e, DecidablePred (p x e)] :
    Bounded 0 (Reg.edge p) :=
  (triple _).congr _

theorem fair (p : L → Nat) (le : ∀ l, p l ≤ d) : Bounded d (Reg.fair p) :=
  (test _ _ _ le).congr _

theorem somewhere (p : L → Prop) [DecidablePred p] : Bounded 1 (Reg.somewhere p) :=
  (all (fun u => ¬ p u)).neg.congr _

theorem ex {R : (Addr → L × J) → Prop} {r : Reg R} (h : Bounded d r) (xs : Listing J) :
    Bounded (d+xs.elems.length+1) (Reg.ex xs r) := by
  constructor
  intro l f n ln pn
  let m := xs.elems.length
  have prod : l*m ≤ iter (m+1) n := Nat.le_trans
    (Nat.mul_le_mul (Nat.le_trans ln (iter_ge_base ..)) (iter_ge_height m n)) (square_le_step _)
  have pos : 0 < iter (m+1) n := Nat.lt_of_lt_of_le pn (iter_ge_base ..)
  have len : ((Listing.fin l).prod xs).elems.length ≤ iter (m+1) n := by simpa [m,Listing.prod_len,Listing.fin_len] using prod
  have out := h.bound (fun i => (f (((Listing.fin l).prod xs).read i).1,(((Listing.fin l).prod xs).read i).2))
    len pos
  rw [← iter_add] at out
  have eq : m+1+d = d+xs.elems.length+1 := by unfold m; omega
  rw [eq] at out
  exact out

theorem allLabels {R : (Addr → L × J) → Prop} {r : Reg R} (h : Bounded d r) (xs : Listing J) :
    Bounded (d+xs.elems.length+3) (Reg.allLabels xs r) := by
  simpa [Reg.allLabels,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
    (h.neg.ex xs).neg.congr _

theorem conj {p : U → (Addr → L) → Prop} (r : ∀ x, Reg (p x))
    (h : ∀ x, Bounded d (r x)) (xs : List U) : Bounded ((d+4)*xs.length) (Reg.conj r xs) := by
  induction xs with
  | nil =>
    exact (all (fun _ : L => True)).congr _
  | cons x xs ih =>
    simpa [Reg.conj,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ((h x).and ih).congr _

theorem every {p : U → (Addr → L) → Prop} (r : ∀ x, Reg (p x))
    (h : ∀ x, Bounded d (r x)) (xs : Listing U) :
    Bounded ((d+4)*xs.elems.length) (Reg.every xs r) :=
  (conj r h xs.elems).congr _

end Bounded
end Cost.Size
