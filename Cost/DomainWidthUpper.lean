import Cost.DomainWidthChain
import Cost.DomainAccess

/-! No double even return implies uniformly bounded minimum generator
treewidth. Work on an arbitrary accepting run. If a subtree lacks a
bounded-width construction, descend to another such subtree, preferring
an unmarked child. Eventually all steps are marked, so from then on all
side trees admit constructions. The original finite generator repeats a
vertex on this tail and the intervening segment can be closed. -/
namespace Index.Domain
open Factor Round
open Factor.Odd (pref pref_succ)
variable {l w : Nat}

namespace Width

private def atAddr (t : InputTree l) (u : Addr) : InputTree l := fun v => t (u++v)

private theorem child_at (t : InputTree l) (u : Addr) (b : Bool) :
    atAddr t (u++[b]) = child (atAddr t u) b := by
  funext v
  simp [atAddr,child]

private theorem repeated {t : InputTree l} (regular : ∃ n, Generated t n)
    (d : Word.Ray) (N : Nat) :
    ∃ i j, N ≤ i ∧ i < j ∧ atAddr t (pref d i) = atAddr t (pref d j) := by
  obtain ⟨n,r,f,a,eq⟩ := regular
  let node i := (pref d i).foldl f r
  obtain ⟨x,_,often⟩ := Selection.often_finite (xs := List.finRange n)
    (p := fun x i => node i = x) (fun k => ⟨k,Nat.le_refl _,_,List.mem_finRange _,rfl⟩)
  obtain ⟨i,hi,start⟩ := often N
  obtain ⟨j,hj,stop⟩ := often (i+1)
  refine ⟨i,j,hi,hj,?_⟩
  funext v
  unfold atAddr
  rw [← eq,← eq,List.foldl_append,List.foldl_append]
  exact congrArg (fun z => a (v.foldl f z)) (start.trans stop.symm)

private theorem segment (hw : 2 ≤ w) {t : InputTree l} (d : Word.Ray) (i j : Nat)
    (lt : i < j) (good : ∀ k, i ≤ k → k < j →
      Closed w (child (atAddr t (pref d k)) (!d k))) :
    Chain w (atAddr t (pref d i)) (atAddr t (pref d j)) := by
  induction gap : j-i generalizing i with
  | zero => omega
  | succ k ih =>
    apply prepend hw (d i) (good _ (Nat.le_refl _) lt)
    rw [← child_at,← pref_succ]
    by_cases h : i+1 = j
    · exact .inl (by rw [h])
    exact .inr (ih (i+1) (by omega) (fun n a b => good n (by omega) b) (by omega))

/-- When both successors remain bad, prefer the unmarked one. -/
private theorem follow (hw : 2 ≤ w) (t : InputTree l) (bad : ¬ Closed w t)
    (mark : Addr → Bool) : ∃ d : Word.Ray, ∀ i,
      ¬ Closed w (atAddr t (pref d i)) ∧
      (d i = mark (pref d i) → Closed w (child (atAddr t (pref d i)) (!d i))) := by
  let A := {u // ¬ Closed w (atAddr t u)}
  have next (u : A) : ∃ b, (¬ Closed w (atAddr t (u.val++[b]))) ∧
      (b = mark u.val → Closed w (child (atAddr t u.val) (!b))) := by
    by_cases h : Closed w (child (atAddr t u.val) (!mark u.val))
    · exact ⟨mark u.val,by rw [child_at]; exact fun a => u.property (combine hw _ a h),fun _ => h⟩
    · exact ⟨!mark u.val,by rwa [child_at],by simp⟩
  obtain ⟨bit,step⟩ := Classical.axiomOfChoice next
  let seq := Nat.rec (motive := fun _ => A) ⟨[],bad⟩
    (fun _ u => ⟨u.val++[bit u],(step u).1⟩)
  let d i := bit (seq i)
  have addr (i) : pref d i = (seq i).val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pref_succ,ih]
  refine ⟨d,fun i => ?_⟩
  rw [addr]
  exact ⟨(seq i).property,(step (seq i)).2⟩

/-- The two large cases in Proposition 32 only need the width of
a cycle and a bound on the generators at the singleton cuts. -/
theorem upper_at (P : Aut l) (h : (tests P).noDouble) (hw : 2 ≤ w)
    (small : ∀ q : P.Q, retained P q → varies P q = false →
      ∀ t, (fromState P q).accepts t → Closed w t)
    (t : InputTree l) (dom : P.accepts t) (regular : ∃ n, Generated t n) : WidthLE t w := by
  apply Closed.width
  obtain ⟨ρ,ok⟩ := dom
  apply Classical.byContradiction
  intro no
  let mark u := (tests P).mark (ρ u) (ρ (u++[false])) (ρ (u++[true]))
  obtain ⟨d,choice⟩ := follow hw t no mark
  have live (i) : (tests P).schema.V (ρ (pref d i)) := by
    refine Bool.and_eq_true_iff.mpr ⟨kept_run P ok _,?_⟩
    cases e : varies P (ρ (pref d i))
    · exact ((choice i).1 (small _ (kept_run P ok _) e _ ⟨_,subtree P ok _⟩)).elim
    · rfl
  have pair := tests_below P ok []
  obtain ⟨N,marked⟩ := (tests P).marked_paths h (ρ := ρ) pair.1 pair.2 d live
  obtain ⟨i,j,hi,lt,same⟩ := repeated regular d N
  have chain := segment hw (t := t) d i j lt (fun k hk _ =>
    (choice k).2 (marked k (by omega)))
  rw [← same] at chain
  exact (choice i).1 chain.close

end Width

open Cost.Prefix.Deactivate (Generator)

private def vertices {n : Nat} (_ : Generator l n) := n

def cutSize (P : Aut l) (q : P.Q) :=
  if h : productive P q then
    if retained P q && !varies P q then vertices (witness P q h) else 0
  else 0

def widthBound (P : Aut l) := (2 :: (List.finRange P.states).map (cutSize P)).max (by simp)

private theorem closed_tree {n : Nat} (G : Generator l n) (size : vertices G ≤ w) :
    Width.Closed w G.tree :=
  Width.small_closed n ⟨G.start,G.next,G.label,fun _ => rfl⟩ (Nat.le.step size)

theorem widthBound_spec (P : Aut l) (h : (tests P).noDouble)
    (t : InputTree l) (dom : P.accepts t) (regular : ∃ n, Generated t n) :
    WidthLE t (widthBound P) := by
  apply Width.upper_at P h (List.le_max_of_mem List.mem_cons_self) _ t dom regular
  intro q kept fixed s a
  have prod := ((retained_iff P _).mp kept).1
  rw [(singleton_iff P q prod fixed s).mp a]
  have size : cutSize P q ≤ widthBound P :=
    List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩))
  simp only [cutSize,dite_eq_left prod,kept,fixed,Bool.not_false,Bool.and_self,ite_true] at size
  exact closed_tree (witness P q prod) size

theorem noDouble_width (P : Aut l) (h : (tests P).noDouble) : BoundedWidth P :=
  ⟨widthBound P,widthBound_spec P h⟩

end Index.Domain
