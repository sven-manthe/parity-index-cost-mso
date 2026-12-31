import Cost.DomainChallenge

/-! A local observation with unique priorities can be added to any
candidate run without changing its priorities. Thus the pumping lemma
applies simultaneously to the observation and the candidate. -/
namespace Index.Domain
open Factor
open Factor.Odd (pref)
open Challenge
variable {l : Nat}

def UniqueColors (A : Aut l) :=
  ∀ t α β, A.Legal t α → A.Legal t β → ∀ u, A.priority (α u) = A.priority (β u)

structure Colors (lo w m : Nat) (p : Addr → Nat) where
  q : Addr → Fin m
  val : Addr → Nat
  range : ∀ u, lo ≤ val u ∧ val u ≤ lo+w
  fair : ∀ δ : Word.Ray, MaxEven (fun i => val (pref δ i))
  noLoop : ∀ (δ : Word.Ray) i j k e, 0 < i → i < j →
    q (pref δ i) = q (pref δ j) → k % 2 = 1 → e % 2 = 0 →
    Peak (fun h => p (pref δ h)) i j k →
    Peak (fun h => val (pref δ h)) i j e → False

namespace Observe
variable (A B : Aut l)

def pairs := (Listing.fin A.states).prod (Listing.fin B.states)
def product : Aut l where
  states := (pairs A B).elems.length
  initial q := let r := (pairs A B).read q; A.initial r.1 && B.initial r.2
  priority q := B.priority ((pairs A B).read q).2
  delta a q x y :=
    let L := pairs A B
    A.delta a (L.read q).1 (L.read x).1 (L.read y).1 &&
    B.delta a (L.read q).2 (L.read x).2 (L.read y).2

def dummy : Aut l where
  states := A.states+1
  initial _ := true
  priority := Fin.cases 0 A.priority
  delta _ _ _ _ := true

def source (z : (product A B).Q) : A.Q := ((pairs A B).read z).1

def guide : (dummy A).Guide (product A B) where
  start := ⟨0,Nat.succ_pos _⟩
  out _ _ _ x y d := (source A B (if d then y else x)).succ

variable {t : InputTree l} {α : (dummy A).Assignment} {β : (product A B).Assignment}

theorem agrees (h : Aut.Guided (guide A B) t α β) {u : Addr} (ne : u ≠ []) :
    (dummy A).priority (α u) = A.priority (source A B (β u)) := by
  induction u using Labeling.snocInd with
  | nil => contradiction
  | snoc u d _ => rw [h.2]; cases d <;> simp [dummy,guide]

theorem correct (uniq : UniqueColors A) (sub : ∀ t, B.accepts t → A.accepts t) :
    Aut.Correct (guide A B) := by
  intro t α β ok h
  have init := Bool.and_eq_true_iff.mp ok.1.1
  have step (u) := Bool.and_eq_true_iff.mp (ok.1.2 u)
  have legal : A.Legal t (source A B ∘ β) := ⟨init.1,fun u => (step u).1⟩
  obtain ⟨r,a⟩ := sub t ⟨fun u => ((pairs A B).read (β u)).2,
    ⟨init.2,fun u => (step u).2⟩,ok.2⟩
  refine ⟨⟨rfl,fun _ => rfl⟩,fun δ => ?_⟩
  have eq (i : Nat) (hi : 0 < i) :
      (dummy A).priority (α (pref δ i)) = A.priority (r (pref δ i)) :=
    (agrees A B h (by intro e; have := congrArg List.length e; simp at this; omega)).trans
      (uniq _ _ _ legal a.1 _)
  obtain ⟨e,par,often,N,tail⟩ := a.2 δ
  refine ⟨e,par,?_,N+1,?_⟩
  · intro n
    obtain ⟨i,hi,hit⟩ := often (n+1)
    exact ⟨i,by omega,(eq i (by omega)).trans hit⟩
  · intro i hi
    dsimp only
    rw [eq i (by omega)]
    exact tail i (by omega)

theorem annotate {lo w : Nat} (range : B.inside lo w) (uniq : UniqueColors A)
    (sub : ∀ t, B.accepts t → A.accepts t) {r : A.Assignment}
    (obs : A.Legal t r) (acc : B.accepts t) :
    Nonempty (Colors lo w (product A B).states (fun u => A.priority (r u))) := by
  obtain ⟨s,a⟩ := acc
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice (fun u => (pairs A B).onto (r u,s u))
  have ok : (product A B).Accepting t q := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [product,hq,obs.1,a.1.1]
    · intro u; simp [product,hq,obs.2,a.1.2]
    · simp only [product,hq]; exact a.2
  obtain ⟨α,h⟩ := Aut.exists_guided (guide A B) t q
  refine ⟨⟨q,(product A B).priority ∘ q,fun u => range _,ok.2,?_⟩⟩
  intro δ i j k e pos lt same odd even peak tgt
  have eq (z : Nat) (hz : i ≤ z) :
      α (pref δ z) = (source A B (q (pref δ z))).succ := by
    cases z with
    | zero => omega
    | succ z => rw [Odd.pref_succ,h.2]; cases δ z <;> rfl
  have color (z : Nat) (hz : i ≤ z) :
      (dummy A).priority (α (pref δ z)) = A.priority (r (pref δ z)) := by
    rw [eq z hz]
    simp [dummy,source,hq]
  apply Aut.no_odd_even_cycle (correct A B uniq sub) ok h (δ := δ) lt
    (by rw [eq i (Nat.le_refl _),eq j (by omega),same]) same odd even _ _ tgt.1 tgt.2
  · obtain ⟨z,hz,g,r⟩ := peak.1
    exact ⟨z,hz,g,(color z hz).trans r⟩
  · intro z hz g
    rw [color z hz]
    exact peak.2 z hz g

end Observe
end Index.Domain
