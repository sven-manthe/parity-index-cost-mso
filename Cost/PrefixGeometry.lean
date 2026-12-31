import Index.Automaton

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

structure Interval where
  ray : Word.Ray
  lo : Nat
  hi : Nat
  h : lo < hi

namespace Interval

def start (I : Interval) := pref I.ray I.lo
def finish (I : Interval) := pref I.ray I.hi

/-- Sources and side subtrees of the steps in the interval. The finish
cone is excluded, even when a different interval starts there. -/
def Own (I : Interval) (u : Addr) := I.start <+: u ∧ ¬ I.finish <+: u

theorem pref_prefix (δ : Word.Ray) {i j : Nat} (le : i ≤ j) :
    pref δ i <+: pref δ j := by
  rw [show j = i+(j-i) by omega, Odd.pref_add]
  exact List.prefix_append _ _

theorem prefix_order {u v w : Addr} (a : u <+: w) (b : v <+: w)
    (le : u.length ≤ v.length) : u <+: v := by
  obtain ⟨suffix, rfl⟩ := b
  rw [List.prefix_iff_eq_take] at a ⊢
  rwa [List.take_append_of_le_length le] at a

theorem start_own (I : Interval) : I.Own I.start := by
  refine ⟨⟨[],by simp⟩,fun h => ?_⟩
  have contra := h.length_le
  simp [start,finish] at contra
  exact Nat.not_le_of_lt I.h contra

theorem enter {I : Interval} {u : Addr} {d : Bool} (can : I.Own (u++[d]))
    (notBefore : ¬ I.Own u) : I.start = u++[d] := by
  have none : ¬ I.start <+: u := fun h =>
    notBefore ⟨h,fun fin => can.2 (fin.trans (List.prefix_append _ _))⟩
  have le : I.start.length ≤ u.length+1 := by simpa using can.1.length_le
  have gt : u.length < I.start.length := Nat.lt_of_not_ge <| fun small =>
    none (prefix_order can.1 (List.prefix_append u [d]) small)
  exact can.1.eq_of_length (by simp; omega)

theorem leave {I : Interval} {u : Addr} {d : Bool} (now : I.Own u)
    (notAfter : ¬ I.Own (u++[d])) : I.finish = u++[d] := by
  have fin : I.finish <+: u++[d] := Classical.byContradiction fun no =>
    notAfter ⟨now.1.trans (List.prefix_append _ _),no⟩
  have le : I.finish.length ≤ u.length+1 := by simpa using fin.length_le
  have gt : u.length < I.finish.length := Nat.lt_of_not_ge <| fun small =>
    now.2 (prefix_order fin (List.prefix_append u [d]) small)
  exact fin.eq_of_length (by simp; omega)

theorem own_source {I : Interval} {j : Nat} (lo : I.lo ≤ j) (hi : j < I.hi) :
    I.Own (pref I.ray j) := by
  refine ⟨pref_prefix _ lo,fun hp => ?_⟩
  have contra := hp.length_le
  simp [finish] at contra
  omega

theorem own_late {I : Interval} {δ : Word.Ray} {j k : Nat} (mem : I.Own (pref δ j))
    (depth : I.hi ≤ j) (after : j ≤ k) : I.Own (pref δ k) := by
  refine ⟨mem.1.trans (pref_prefix _ after),fun fin => mem.2 ?_⟩
  exact prefix_order fin (pref_prefix _ after) (by simpa [finish] using depth)

end Interval

variable {r : Nat} (I : Fin r → Interval)

/-- The selected paths cannot diverge at step sources of a replacement. -/
def ForkFree :=
  ∀ i j k, (I i).lo ≤ k → k < (I i).hi →
    pref (I i).ray k = pref (I j).ray k → (I i).ray k = (I j).ray k

def DisjointSources :=
  ∀ i j k, (I i).lo ≤ k → k < (I i).hi → (I j).lo ≤ k → k < (I j).hi →
    pref (I i).ray k = pref (I j).ray k → i = j

private theorem agrees_through {I : Fin r → Interval} (free : ForkFree I)
    (i j : Fin r) (start : pref (I j).ray (I i).lo = (I i).start)
    (k : Nat) (lo : (I i).lo ≤ k) (hi : k ≤ (I i).hi) :
    pref (I i).ray k = pref (I j).ray k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases eq : k+1 = (I i).lo
    · simpa only [eq,Interval.start] using start.symm
    · have h := ih (by omega) (by omega)
      rw [Odd.pref_succ, Odd.pref_succ, h, free i j k (by omega) (by omega) h]

theorem own_on_selected {I : Fin r → Interval} (free : ForkFree I)
    {i j : Fin r} {k : Nat} (mem : (I i).Own (pref (I j).ray k)) :
    (I i).lo ≤ k ∧ k < (I i).hi ∧ pref (I i).ray k = pref (I j).ray k := by
  have lo : (I i).lo ≤ k := by simpa [Interval.start] using mem.1.length_le
  have init : pref (I j).ray (I i).lo = (I i).start := by
    have := Interval.prefix_order mem.1 (Interval.pref_prefix _ lo) (by simp [Interval.start])
    exact (this.eq_of_length (by simp [Interval.start])).symm
  have hi : k < (I i).hi := by
    apply Nat.lt_of_not_ge
    intro bound
    have agree := agrees_through free i j init _ (Nat.le_of_lt (I i).h) (Nat.le_refl _)
    apply mem.2
    simpa [Interval.finish,agree] using
      Interval.pref_prefix (I j).ray (i := (I i).hi) bound
  exact ⟨lo,hi,agrees_through free i j init _ lo (Nat.le_of_lt hi)⟩

/-- A common owned node would force the later start into the earlier
interval's spine, making that start a common step source. -/
theorem disjoint_owned {I : Fin r → Interval} (free : ForkFree I)
    (disj : DisjointSources I) {u : Addr} {i j : Fin r}
    (a : (I i).Own u) (b : (I j).Own u) : i = j := by
  have compare (i j : Fin r) (a : (I i).Own u) (b : (I j).Own u)
      (order : (I i).lo ≤ (I j).lo) : i = j := by
    have atStart : (I i).Own (I j).start := ⟨
      Interval.prefix_order a.1 b.1 (by simpa [Interval.start] using order),
      fun fin => a.2 (fin.trans b.1)⟩
    obtain ⟨lo,hi,eq⟩ := own_on_selected free (k := (I j).lo) atStart
    exact disj i j _ lo hi (Nat.le_refl _) (I j).h eq
  rcases Nat.le_total (I i).lo (I j).lo with left | right
  · exact compare i j a b left
  · exact (compare j i b a right).symm

end Cost.Prefix
