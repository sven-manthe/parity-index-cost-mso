import Cost.DomainChallenge
import Cost.GuardPath
import Index.Sharp.UFacts

/-! The two score increases. At odd levels finitely many calls force
a repeated state. At even levels an unbounded sequence of calls forces
the increase by parity along one infinite branch. -/
namespace Index.Domain.Challenge
open Factor
open Factor.Odd (pref pref_succ)
open Cost.Projection.Guard (On nested take_pref)

variable {lo w m : Nat} {p : Paint} (A : Answer lo w m p)
  {u v z : Addr} {c e : Nat}

def scores (δ : Word.Ray) (i : Nat) := A.score (pref δ i) (δ i)

/-- Half-open, nonempty segment. Source priorities are bounded by c,
and some edge score reaches at least e. -/
structure Segment (c e : Nat) (u v : Addr) : Prop where
  more : ∃ d r, v = u ++ d :: r
  bound : ∀ δ, On δ v → ∀ i, u.length ≤ i → i < v.length → p (pref δ i) ≤ c
  hit : ∀ δ, On δ v → ∃ i, u.length ≤ i ∧ i < v.length ∧ e ≤ scores A δ i

namespace Segment
variable {A}

theorem lt (s : Segment A c e u v) : u.length < v.length := by
  obtain ⟨_,_,rfl⟩ := s.more
  simp

theorem before (s : Segment A c e u v) {δ} (h : On δ v) : On δ u := by
  obtain ⟨_,_,rfl⟩ := s.more
  exact h.cut

theorem single (A : Answer lo w m p) (h : p u ≤ c) (d : Bool) :
    Segment A c lo u (u++[d]) := by
  refine ⟨⟨d,[],rfl⟩,?_,?_⟩
  · intro δ onV i hi lt
    simp at lt
    rw [show i = u.length by omega,onV.cut]
    exact h
  · intro δ _
    exact ⟨u.length,Nat.le_refl _,by simp,(A.range _ _).1⟩

theorem join {c' e' C E : Nat} (s : Segment A c e u v) (t : Segment A c' e' v z)
    (l : c ≤ C) (r : c' ≤ C) (high : E ≤ e ∨ E ≤ e') : Segment A C E u z := by
  constructor
  · obtain ⟨d,a,rfl⟩ := s.more
    obtain ⟨b,w,rfl⟩ := t.more
    exact ⟨d,a ++ b :: w,by simp⟩
  · intro δ h i lo hi
    by_cases cut : i < v.length
    · exact Nat.le_trans (s.bound δ (t.before h) i lo cut) l
    exact Nat.le_trans (t.bound δ h i (by omega) hi) r
  · intro δ h
    rcases high with high|high
    · obtain ⟨i,lo,hi,hit⟩ := s.hit δ (t.before h)
      exact ⟨i,lo,Nat.lt_trans hi t.lt,Nat.le_trans high hit⟩
    obtain ⟨i,lo,hi,hit⟩ := t.hit δ h
    exact ⟨i,Nat.le_trans (Nat.le_of_lt s.lt) lo,hi,Nat.le_trans high hit⟩

theorem span {f : Nat → Addr} {i j : Nat} (lt : i < j)
    (h : ∀ k, i ≤ k → k < j → Segment A c e (f k) (f (k+1))) :
    Segment A c e (f i) (f j) := by
  induction lt with
  | refl => exact h _ (Nat.le_refl _) (Nat.lt_succ_self _)
  | @step k lt ih =>
    exact (ih (fun _ lo hi => h _ lo (by omega))).join (h k (Nat.le_of_lt lt) (Nat.lt_succ_self _))
      (Nat.le_refl _) (Nat.le_refl _) (.inl (Nat.le_refl _))

/-- The state and source priority at the far endpoint are excluded
from both maxima. The endpoint state closes the loop. -/
theorem odd (odd : (c+1) % 2 = 1) (f : Nat → Addr)
    (level : ∀ i, i < m+1 → p (f i) = c+1)
    (part : ∀ i, i < m+1 → Segment A (c+1) c (f i) (f (i+1))) :
    Segment A (c+1) (c+1) (f 0) (f (m+1)) := by
  have full := span (Nat.succ_pos m) (fun k _ h => part k h)
  refine ⟨full.more,full.bound,?_⟩
  intro δ h
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,lt,eq⟩ := Sharp.finite_collision (fun k : Fin (m+1) => A.state (f k.val))
  have loop := span lt (fun k _ h => part k (by omega))
  have endj := (span j.isLt (fun k _ h => part k h)).before h
  have starti := loop.before endj
  have le : (f 0).length ≤ (f i.val).length := by
    rcases Nat.eq_zero_or_pos i.val with z|pos
    · rw [z]; exact Nat.le_refl _
    exact Nat.le_of_lt (span pos (fun k _ h => part k (by omega))).lt
  have last := (span j.isLt (fun k _ h => part k h)).lt
  have small (k) (a : (f i.val).length ≤ k) (b : k < (f j.val).length) :
      scores A δ k ≤ c := by
    exact Nat.le_of_not_gt (fun big => no ⟨k,by omega,by omega,big⟩)
  apply A.noLoop δ _ _ (c+1) c loop.lt _ odd (by omega)
  · refine ⟨⟨_,Nat.le_refl _,loop.lt,?_⟩,loop.bound δ endj⟩
    dsimp only
    rw [starti]
    exact level _ i.isLt
  · obtain ⟨k,a,b,hit⟩ := loop.hit δ endj
    exact ⟨⟨k,a,b,Nat.le_antisymm (small k a b) hit⟩,small⟩
  · rw [starti,endj]
    exact eq

private theorem score_eq {δ γ : Word.Ray} (u : Addr) (a : On δ u) (b : On γ u)
    (i : Nat) (h : i < u.length) : scores A δ i = scores A γ i := by
  have same (j) (le : j ≤ u.length) : pref δ j = pref γ j := by
    rw [← take_pref (δ := δ) le,← take_pref (δ := γ) le,a,b]
  have next := same (i+1) h
  rw [pref_succ,pref_succ,same i (Nat.le_of_lt h)] at next
  have dir : δ i = γ i := by simpa using next
  rw [scores,scores,same i (Nat.le_of_lt h),dir]

theorem even (even : (c+1) % 2 = 0) (f : Nat → Addr)
    (part : ∀ i, Segment A (c+1) c (f i) (f (i+1))) :
    ∃ n, Segment A (c+1) (c+1) (f 0) (f n) := by
  obtain ⟨δ,onF⟩ := nested f (fun i => (part i).more)
  have length (i) : i ≤ (f i).length := by
    induction i with
    | zero => omega
    | succ i ih => exact Nat.lt_of_le_of_lt ih (part i).lt
  obtain ⟨e,par,often,N,upper⟩ := A.fair δ
  obtain ⟨i,lo,_,hit⟩ := (part N).hit δ (onF _)
  have le : c ≤ e := Nat.le_trans hit (upper i (Nat.le_trans (length _) lo))
  obtain ⟨j,hj,ej⟩ := often (f 0).length
  have full := span (Nat.succ_pos j) (fun k _ _ => part k)
  refine ⟨j+1,full.more,full.bound,?_⟩
  intro γ h
  refine ⟨j,hj,length _,?_⟩
  rw [score_eq _ h (onF _) _ (length _)]
  change scores A δ j = e at ej
  omega

end Segment
end Index.Domain.Challenge
