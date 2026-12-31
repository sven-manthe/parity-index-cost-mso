import Cost.DomainAccumCompact

/-! A safety automaton for the accumulation points of an arbitrary
regular language. Its state is an original state and one bit.
Every state must be productive. A marked state must admit at least
two different accepted subtrees and have a marked child. Thus a mark
propagates from the root as far as any prescribed finite cut. -/
namespace Index.Domain
open Factor
open Cost.Prefix (inhabitedTree inhabitedTree_iff)

variable {l : Nat} (D : Aut l)

namespace Accum
abbrev Q := D.Q × Bool
def states : Listing (Q D) := (Listing.fin D.states).prod .bool

def rule (a : Fin l) (q x y : Q D) :=
  D.delta a q.1 x.1 y.1 && productive D q.1 &&
    (!q.2 || (varies D q.1 && (x.2 || y.2)))

def Run (t : InputTree l) (r : Addr → Q D) : Prop :=
  (D.initial (r []).1 ∧ (r []).2) ∧ ∀ u,
    D.delta (t u) (r u).1 (r (u++[false])).1 (r (u++[true])).1 ∧
    productive D (r u).1 ∧ ((r u).2 → varies D (r u).1 ∧
      ((r (u++[false])).2 ∨ (r (u++[true])).2))

theorem rule_iff (a : Fin l) (q x y : Q D) :
    rule D a q x y ↔ D.delta a q.1 x.1 y.1 ∧ productive D q.1 ∧
      (q.2 → varies D q.1 ∧ (x.2 ∨ y.2)) := by
  cases h : q.2 <;> simp [rule,h,and_assoc]

def part (t : InputTree l) (u : Addr) : InputTree l := fun v => t (u++v)

variable {t : InputTree l}

/-- Complete a finite prefix to a genuine accepting run. At the cut,
a marked state can be completed in a way that differs from the target.
Above the cut one differing child suffices. -/
theorem complete {r : Addr → Q D} (ok : Run D t r) (u : Addr) (n : Nat) :
    ∃ s, (fromState D (r u).1).accepts s ∧ Agree s (part t u) n ∧
      ((r u).2 → s ≠ part t u) := by
  induction n generalizing u with
  | zero =>
    by_cases h : (r u).2
    · obtain ⟨s,v,hs,hv,ne⟩ := (varies_iff D _).mp (((ok.2 u).2.2 h).1)
      by_cases e : s = part t u
      · exact ⟨_,hv,by simp [Agree],fun _ eq => ne (e.trans eq.symm)⟩
      exact ⟨_,hs,by simp [Agree],fun _ => e⟩
    exact ⟨_,witness_accepts D _ (ok.2 u).2.1,by simp [Agree],fun mark => (h mark).elim⟩
  | succ n ih =>
    obtain ⟨s,hs,ls,ds⟩ := ih (u++[false])
    obtain ⟨v,hv,lv,dv⟩ := ih (u++[true])
    refine ⟨_,graft_accepts D (ok.2 u).1 hs hv,?_,?_⟩
    · rintro (_|⟨_|_,w⟩) hw
      · simp [graft,part]
      · simpa [graft,part] using ls w (Nat.lt_of_succ_lt_succ hw)
      · simpa [graft,part] using lv w (Nat.lt_of_succ_lt_succ hw)
    · intro mark e
      rcases ((ok.2 u).2.2 mark).2 with m|m
      · apply ds m
        funext w
        simpa [graft,part] using congrFun e (false :: w)
      · apply dv m
        funext w
        simpa [graft,part] using congrFun e (true :: w)

theorem sound {r : Addr → Q D} (ok : Run D t r) : Accumulation D t := by
  intro n
  obtain ⟨s,⟨ρ,acc⟩,e,ne⟩ := complete D ok [] n
  have root : ρ [] = (r []).1 := root_state D acc
  exact ⟨s,⟨ρ,⟨root.symm ▸ ok.1.1,acc.1.2⟩,acc.2⟩,e,ne ok.1.2⟩

/-- On approximating inputs mark exactly the subtrees that differ
from the limit. The limit of these annotations retains its marks only
at variable states, as the same state recurs arbitrarily late. -/
theorem exists_run (h : Accumulation D t) : ∃ r, Run D t r := by
  classical
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice h
  obtain ⟨σ,acc⟩ := Classical.axiomOfChoice (fun i => (hs i).1)
  let a (i : Nat) (u : Addr) : Q D := (σ i u,decide (part (s i) u ≠ part t u))
  obtain ⟨r,hit⟩ := compact (states D) a
  refine ⟨r,?_,?_⟩
  · obtain ⟨i,_,e⟩ := hit 1 0
    rw [← e [] (by decide)]
    exact ⟨(acc i).1.1,decide_eq_true (hs i).2.2⟩
  intro u
  obtain ⟨i,hi,e⟩ := hit (u.length+2) (u.length+1)
  rw [← e u (by omega),← e (u++[false]) (by simp),← e (u++[true]) (by simp)]
  have eq := (hs i).2.1 u hi
  refine ⟨eq ▸ (acc i).1.2 u,at_node D (acc i) u,?_⟩
  intro mark
  have diff : part (s i) u ≠ part t u := of_decide_eq_true mark
  constructor
  · apply (varies_iff D _).mpr
    have mismatch : ∃ v, part (s i) u v ≠ part t u v := by
      exact Classical.byContradiction fun no =>
        diff (funext fun v => Classical.byContradiction fun ne => no ⟨v,ne⟩)
    obtain ⟨v,hv⟩ := mismatch
    obtain ⟨j,hj,e'⟩ := hit (u.length+2) ((u++v).length+1)
    have same : σ j u = σ i u := congrArg Prod.fst
      ((e' u (by omega)).trans (e u (by omega)).symm)
    have other := subtree D (acc j) u
    rw [same] at other
    refine ⟨part (s i) u,part (s j) u,⟨_,subtree D (acc i) u⟩,⟨_,other⟩,?_⟩
    intro sameTree
    exact hv ((congrFun sameTree v).trans ((hs j).2.1 _ hj))
  · by_cases left : part (s i) (u++[false]) = part t (u++[false])
    · right
      apply decide_eq_true
      intro right
      apply diff
      funext v
      cases v with
      | nil => simpa [part] using eq
      | cons d v =>
        cases d
        · simpa [part] using congrFun left v
        · simpa [part] using congrFun right v
    exact .inl (decide_eq_true left)

end Accum

open Accum in
def accumulation : Aut l where
  states := (states D).elems.length
  initial q := D.initial ((states D).read q).1 && ((states D).read q).2
  priority _ := 0
  delta a q x y := rule D a ((states D).read q) ((states D).read x) ((states D).read y)

open Accum in
theorem accumulation_iff (t : InputTree l) :
    (accumulation D).accepts t ↔ Accumulation D t := by
  constructor
  · rintro ⟨ρ,⟨init,step⟩,_⟩
    exact sound D (r := fun u => (states D).read (ρ u))
      ⟨Bool.and_eq_true_iff.mp init,fun u => (rule_iff D _ _ _ _).mp (step u)⟩
  · intro h
    obtain ⟨r,init,step⟩ := exists_run D h
    refine ⟨fun u => (states D).code (r u),⟨?_,?_⟩,
      fun _ => ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩⟩
    · simpa only [accumulation,Listing.read_code,Bool.and_eq_true] using init
    · intro u
      simpa only [accumulation,Listing.read_code,rule_iff] using step u

def finiteTest := !(inhabitedTree (accumulation D))

theorem finiteTest_iff : finiteTest D = true ↔ FiniteLanguage D := by
  simp only [finiteTest,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,inhabitedTree_iff,
    accumulation_iff,← infinite_iff,Classical.not_not]

end Index.Domain
