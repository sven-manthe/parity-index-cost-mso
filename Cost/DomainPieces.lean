import Cost.DomainRead
import Cost.DomainEncoding

/-! Run fragments for the two returns. Each fragment contains all
side trees and their accepting runs. No assumption of regularity is
needed for the fillings. -/
namespace Index.Domain.Lower
open Factor Challenge
open Factor.Odd (pref pref_succ)
variable {l : Nat} {P : Aut l}

abbrev Piece (P : Aut l) := Addr → Fin l × P.Q

def pr (P : Aut l) (s : Piece P) (u : Addr) := P.priority (s u).2
def Above (P : Aut l) (q : P.Q) (s : Piece P) := (s []).2 = q
def Safe (P : Aut l) (s : Piece P) (n : Nat) :=
  ∀ u : Addr, u.length < n → P.delta (s u).1 (s u).2 (s (u++[false])).2 (s (u++[true])).2

def Done (P : Aut l) (q : P.Q) (s : Piece P) :=
  Above P q s ∧ (∀ n, Safe P s n) ∧ ∀ δ : Word.Ray, MaxEven (fun i => pr P s (pref δ i))

def Same {α : Type} (n : Nat) (s t : Addr → α) := ∀ u : Addr, u.length < n → s u = t u

theorem done_iff {q : P.Q} {s : Piece P} : Done P q s ↔
    (fromState P q).Accepting (Prod.fst ∘ s) (Prod.snd ∘ s) := by
  constructor
  · rintro ⟨root,ok,fair⟩
    exact ⟨⟨by simpa [fromState,Above] using root,fun u => ok _ u (Nat.lt_succ_self _)⟩,fair⟩
  · intro h
    exact ⟨root_state P h,fun _ u _ => h.1.2 u,h.2⟩

def tree (s : Piece P) : InputTree l := Prod.fst ∘ s

theorem tree_below (s : Piece P) (u) : below (tree s) u = tree (below s u) := rfl

theorem filler {q : P.Q} (h : productive P q) :
    ∃ (s : Piece P) (T : Encoding.Fixed l), Done P q s ∧ tree s = T.tree := by
  have generic (T : Encoding.Fixed l) (a : (fromState P q).accepts T.tree) :
      ∃ (s : Piece P) (U : Encoding.Fixed l), Done P q s ∧ tree s = U.tree := by
    obtain ⟨ρ,ok⟩ := a
    exact ⟨fun u => (T.tree u,ρ u),T,done_iff.mpr ok,rfl⟩
  obtain ⟨t,n,ok,i,f,g,e⟩ := Cost.Prefix.regular_basis _ ((productive_iff P q).mp h)
  let F : Encoding.Fixed l := ⟨n,i,f,g⟩
  have eq : F.tree = t := funext e
  exact generic F (eq.symm ▸ ok)

def sweep (f : Addr → Nat) : Addr → Nat
  | [] => 0
  | d::v => max (f []) (sweep (below f [d]) v)

theorem sweep_append (f : Addr → Nat) (a b : Addr) :
    sweep f (a++b) = max (sweep f a) (sweep (below f a) b) := by
  induction a generalizing f with
  | nil => simp [sweep]; rfl
  | cons d a ih =>
    rw [List.cons_append,sweep,ih,sweep,Nat.max_assoc]
    rfl

theorem sweep_peak (f : Addr → Nat) (v : Addr) (pos : v ≠ []) :
    OnPath f [] v (sweep f v) := by
  induction v generalizing f with
  | nil => contradiction
  | cons d v ih =>
    rw [sweep]
    cases v with
    | nil =>
      simp only [sweep,Nat.max_zero]
      refine ⟨⟨0,by simp,rfl⟩,fun i hi => ?_⟩
      have : i = 0 := by simpa using hi
      subst i; exact Nat.le_refl _
    | cons e v =>
      obtain ⟨⟨i,lt,h⟩,le⟩ := ih (below f [d]) (by simp)
      constructor
      · rcases Nat.le_total (f []) (sweep (below f [d]) (e::v)) with r|r
        · rw [Nat.max_eq_right r]
          exact ⟨i+1,by simpa using lt,h⟩
        · rw [Nat.max_eq_left r]
          exact ⟨0,by simp,rfl⟩
      · rintro (_|j) hj
        · exact Nat.le_max_left ..
        · exact Nat.le_trans (le j (by simpa using hj)) (Nat.le_max_right ..)

def Bad (P : Aut l) (s : Piece P) (δ : Word.Ray) :=
  ¬ MaxEven (fun i => pr P s (pref δ i))

theorem Bad.tail {s : Piece P} {δ : Word.Ray} (bad : Bad P s δ)
    {a : Addr} (visit : Visits δ a) :
    Bad P (below s a) (fun i => δ (a.length+i)) := by
  rintro ⟨e,par,often,N,bound⟩
  apply bad
  have eq (i) : pr P s (pref δ (a.length+i)) =
      pr P (below s a) (pref (fun j => δ (a.length+j)) i) := by
    unfold Visits at visit
    rw [Odd.pref_add,visit]; rfl
  refine ⟨e,par,?_,a.length+N,?_⟩
  · intro n
    obtain ⟨i,hi,hit⟩ := often n
    exact ⟨a.length+i,by omega,(eq _).trans hit⟩
  · intro i hi
    have e' := Nat.le_trans (Nat.le_of_eq (eq (i-a.length))) (bound _ (by omega))
    rwa [Nat.add_sub_of_le (by omega : a.length ≤ i)] at e'

theorem Bad.avoid {s : Piece P} {δ : Word.Ray} (bad : Bad P s δ) {a : Addr} (v : Visits δ a)
    {q : P.Q} (h : Done P q (below s a)) : False :=
  bad.tail v (h.2.2 _)

theorem visit_child {δ : Word.Ray} {a : Addr} (v : Visits δ a) (d : Bool)
    (h : ¬ Visits δ (a++[!d])) : Visits δ (a++[d]) := by
  have e := v.next
  cases b : δ a.length <;> cases d <;> rw [b] at e <;> first | exact e | exact (h e).elim

structure Pipe (P : Aut l) (q x : P.Q) where
  path : Addr
  peak : Nat
  fill : Piece P → Piece P
  stem : Encoding.Stem l
  display : ∀ t, tree (fill t) = Encoding.fill stem (tree t)
  recover : ∀ t, below (fill t) path = t
  root : ∀ t, Above P x t → Above P q (fill t)
  safe : ∀ t, Above P x t → ∀ n, Safe P t n → Safe P (fill t) n
  same : ∀ n t u, Same n t u → Same n (fill t) (fill u)
  high : ∀ t, sweep (pr P (fill t)) path = peak
  follow : ∀ (s : Piece P) δ a t, Bad P s δ → Visits δ a → below s a = fill t →
    Visits δ (a++path)
end Index.Domain.Lower
