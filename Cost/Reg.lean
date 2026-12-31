import Cost.Union

/-! Effective closure of regular tree predicates. The input letter
can be any finite observation of a (possibly larger) mathematical
alphabet. Correctness is invariant under repeated letter codes. -/
namespace Cost
open Index Index.Factor

structure Reg {L : Type} (P : (Addr → L) → Prop) where
  code : ∀ {l : Nat}, (Fin l → L) → Aut l
  iff : ∀ {l : Nat} (f : Fin l → L) (t : InputTree l), (code f).accepts t ↔ P (fun u => f (t u))

namespace Reg
variable {L X J : Type} {P Q : (Addr → L) → Prop}

def congr (r : Reg P) (h : ∀ t, P t ↔ Q t) : Reg Q :=
  ⟨r.code,fun f t => (r.iff f t).trans (h _)⟩

def map (r : Reg P) (f : J → L) : Reg (fun t : Addr → J => P (fun u => f (t u))) :=
  ⟨fun g => r.code (fun x => f (g x)),fun _g t => r.iff _ t⟩

def or (r : Reg P) (s : Reg Q) : Reg (fun t => P t ∨ Q t) :=
  ⟨fun f => union (r.code f) (s.code f),fun f t =>
    (union_iff ..).trans (or_congr (r.iff f t) (s.iff f t))⟩

def neg (r : Reg P) : Reg (fun t => ¬ P t) :=
  ⟨fun f => guidableComplement.build (r.code f),fun f t =>
    (guidableComplement.correct ..).trans (not_congr (r.iff f t))⟩

def and (r : Reg P) (s : Reg Q) : Reg (fun t => P t ∧ Q t) :=
  (r.neg.or s.neg).neg.congr fun t => by simp

def implies (r : Reg P) (s : Reg Q) : Reg (fun t => P t → Q t) :=
  (r.neg.or s).congr fun t => Classical.or_iff_not_imp_left.trans (by simp)

def equiv (r : Reg P) (s : Reg Q) : Reg (fun t => P t ↔ Q t) :=
  ((r.implies s).and (s.implies r)).congr fun _ => iff_iff_implies_and_implies.symm

def basic (init : L → Bool) (rule : L → L → L → Bool) (pr : L → Nat)
    {l : Nat} (f : Fin l → L) : Aut l where
  states := l
  initial q := init (f q)
  priority q := pr (f q)
  delta x q a b := decide (x = q) && rule (f q) (f a) (f b)

def test (init : L → Bool) (rule : L → L → L → Bool) (pr : L → Nat) :
    Reg (fun t : Addr → L => init (t []) = true ∧
      (∀ u, rule (t u) (t (u++[false])) (t (u++[true])) = true) ∧
      ∀ δ : Word.Ray, MaxEven (fun i => pr (t (Odd.pref δ i)))) := by
  refine ⟨basic init rule pr,?_⟩
  intro l f t
  constructor
  · rintro ⟨q,⟨h,s⟩,fair⟩
    change InputTree l at q
    have eq : t = q := funext fun u => of_decide_eq_true (Bool.and_eq_true_iff.mp (s u)).1
    subst q
    exact ⟨h,fun u => (Bool.and_eq_true_iff.mp (s u)).2,fair⟩
  · rintro ⟨h,s,fair⟩
    exact ⟨t,⟨h,fun u => Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,s u⟩⟩,fair⟩

theorem zero : MaxEven (fun _ => 0) :=
  ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩

def top (p : L → Prop) [DecidablePred p] : Reg (fun t => p (t [])) :=
  (test (fun x => decide (p x)) (fun _ _ _ => true) (fun _ => 0)).congr
    fun t => by simp [zero]

def all (p : L → Prop) [DecidablePred p] : Reg (fun t => ∀ u, p (t u)) :=
  (test (fun _ => true) (fun x _ _ => decide (p x)) (fun _ => 0)).congr
    fun t => by simp [zero]

def triple (p : L → L → L → Prop) [∀ x y, DecidablePred (p x y)] :
    Reg (fun t => ∀ u, p (t u) (t (u++[false])) (t (u++[true]))) :=
  (test (fun _ => true) (fun x y z => decide (p x y z)) (fun _ => 0)).congr
    fun t => by simp [zero]

def edge (p : L → Bool → L → Prop) [∀ x d, DecidablePred (p x d)] :
    Reg (fun t => ∀ u d, p (t u) d (t (u++[d]))) :=
  (triple (fun x y z => p x false y ∧ p x true z)).congr fun t => by
    exact ⟨fun h u d => by cases d; exact (h u).1; exact (h u).2,
      fun h u => ⟨h u false,h u true⟩⟩

def somewhere (p : L → Prop) [DecidablePred p] : Reg (fun t => ∃ u, p (t u)) :=
  (all (fun x => ¬p x)).neg.congr fun t => by simp

def fair (p : L → Nat) : Reg (fun t => ∀ δ : Word.Ray, MaxEven (fun i => p (t (Odd.pref δ i)))) :=
  (test (fun _ => true) (fun _ _ _ => true) p).congr fun t => by simp

def conj {p : X → (Addr → L) → Prop} (r : ∀ x, Reg (p x)) :
    (xs : List X) → Reg (fun t => ∀ x ∈ xs, p x t)
  | [] => (all (fun _ : L => True)).congr fun t => by simp
  | x :: xs => ((r x).and (conj r xs)).congr fun t => by simp

def every (xs : Listing X) {p : X → (Addr → L) → Prop} (r : ∀ x, Reg (p x)) :
    Reg (fun t => ∀ x, p x t) :=
  (conj r xs.elems).congr fun _ => ⟨fun h x => h x (xs.covers x),fun h x _ => h x⟩

def ex (xs : Listing X) {R : (Addr → L × X) → Prop} (r : Reg R) :
    Reg (fun t : Addr → L => ∃ x : Addr → X, R (fun u => (t u,x u))) := by
  let ls (l : Nat) := (Listing.fin l).prod xs
  let read {l : Nat} (f : Fin l → L) (i : (ls l).Id) :=
    (f ((ls l).read i).1,((ls l).read i).2)
  let fiber {l : Nat} (a : Fin l) (i : (ls l).Id) := decide (a = ((ls l).read i).1)
  refine ⟨fun f => Prefix.projectAut (r.code (read f)) fiber,?_⟩
  intro l f t
  rw [Prefix.projectAut_iff]
  constructor
  · rintro ⟨s,h,acc⟩
    have e : t = (fun u => ((ls l).read (s u)).1) := funext fun u => of_decide_eq_true (h u)
    rw [e]
    exact ⟨fun u => ((ls l).read (s u)).2,(r.iff _ _).mp acc⟩
  · rintro ⟨x,h⟩
    obtain ⟨s,hs⟩ := Classical.axiomOfChoice (fun u => (ls l).onto (t u,x u))
    exact ⟨s,fun u => decide_eq_true (by rw [hs]),(r.iff _ _).mpr (by simpa only [read,hs])⟩

def allLabels (xs : Listing X) {R : (Addr → L × X) → Prop} (r : Reg R) :
    Reg (fun t : Addr → L => ∀ x : Addr → X, R (fun u => (t u,x u))) :=
  (ex xs r.neg).neg.congr fun t => by simp

end Reg
end Cost
