import Cost.PrefixPatch

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l : Nat}

/-- The other child at a step, whose entire subtree is left off the path. -/
def sideRoot (δ : Word.Ray) (i : Nat) : Addr := pref δ i ++ [!δ i]

theorem sideRoot_not_prefix {δ : Word.Ray} {i j : Nat} (lt : i < j) :
    ¬ sideRoot δ i <+: pref δ j := by
  intro p
  have sub := Interval.prefix_order p (Interval.pref_prefix δ (i := i+1) (j := j) (by omega))
    (by simp [sideRoot])
  have eq := sub.eq_of_length (by simp [sideRoot])
  rw [sideRoot,Odd.pref_succ] at eq
  have bit := (List.append_inj eq rfl).2
  simp at bit

def ScoreSite (δ : Word.Ray) (i : Nat) (u : Addr) :=
  u = pref δ i ∨ sideRoot δ i <+: u

theorem site_unique {δ : Word.Ray} {i j : Nat} {u : Addr}
    (a : ScoreSite δ i u) (b : ScoreSite δ j u) : i = j := by
  have ordered (i j) (lt : i < j) (a : ScoreSite δ i u) (b : ScoreSite δ j u) : False := by
    have prefJ : pref δ j <+: u := by
      rcases b with rfl | other
      · exact ⟨[],by simp⟩
      · exact (List.prefix_append _ [!δ j]).trans other
    rcases a with rfl | side
    · have := prefJ.length_le
      simp at this
      omega
    · apply sideRoot_not_prefix lt
      exact Interval.prefix_order side prefJ (by simp [sideRoot]; omega)
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (ordered i j lt a b).elim
  · exact eq
  · exact (ordered j i gt b a).elim

theorem site_owned {I : Interval} {i : Nat} {u : Addr} (lo : I.lo ≤ i) (hi : i < I.hi)
    (site : ScoreSite I.ray i u) : I.Own u := by
  rcases site with rfl | side
  · exact Interval.own_source lo hi
  refine ⟨(Interval.pref_prefix _ lo).trans ((List.prefix_append _ [!I.ray i]).trans side),
    fun fin => sideRoot_not_prefix (δ := I.ray) hi ?_⟩
  exact Interval.prefix_order side fin (by simp [sideRoot]; omega)

theorem owned_site {I : Interval} {u : Addr} (h : I.Own u) :
    ∃ i, I.lo ≤ i ∧ i < I.hi ∧ ScoreSite I.ray i u := by
  obtain ⟨j, no, minimal⟩ := Index.Round.least_nat (p := fun j => ¬ pref I.ray j <+: u) ⟨I.hi,h.2⟩
  have jh := minimal I.hi h.2
  have low : I.lo < j := by
    apply Nat.lt_of_not_ge
    intro bound
    exact no ((Interval.pref_prefix _ bound).trans h.1)
  have prev : pref I.ray (j-1) <+: u := Classical.byContradiction fun bad =>
    Nat.not_le_of_lt (by omega : j-1 < j) (minimal _ bad)
  refine ⟨j-1,by omega,by omega,?_⟩
  obtain ⟨w,eq⟩ := prev
  cases w with
  | nil => exact .inl (by simpa using eq.symm)
  | cons d w =>
    have diff : d ≠ I.ray (j-1) := by
      intro same
      apply no
      refine ⟨w,?_⟩
      rw [show j = j-1+1 by omega,Odd.pref_succ,List.append_assoc,← same]
      exact eq
    have opp : d = !I.ray (j-1) := by cases d <;> cases f : I.ray (j-1) <;> simp_all
    exact .inr ⟨w,by simpa [sideRoot,List.append_assoc,← opp] using eq⟩

/-- Each scoring step has a witness either at its source or in the
subtree on its other edge. -/
def Scores (hits : Fin l → Prop) (t : InputTree l) (δ : Word.Ray) (i : Nat) :=
  ∃ u, ScoreSite δ i u ∧ hits (t u)

def AtLeast (a : Nat) (P : Addr → Prop) :=
  ∃ u : Fin a → Addr, (∀ i j, u i = u j → i = j) ∧ ∀ i, P (u i)

def ManyScores (a : Nat) (I : Interval) (hits : Fin l → Prop) (t : InputTree l) :=
  ∃ scores : Fin a → Nat, (∀ i j, scores i = scores j → i = j) ∧
    ∀ j, I.lo ≤ scores j ∧ scores j < I.hi ∧ Scores hits t I.ray (scores j)

theorem manyScores_invariant {t u : InputTree l} {I : Interval} {a : Nat}
    {hits : Fin l → Prop} (h : ManyScores a I hits t)
    (eq : ∀ x, I.Own x → u x = t x) : ManyScores a I hits u := by
  obtain ⟨s,inj,hs⟩ := h
  refine ⟨s,inj,fun j => ?_⟩
  obtain ⟨lo,hi,x,hx,mark⟩ := hs j
  exact ⟨lo,hi,x,hx,by simpa only [eq _ (site_owned lo hi hx)] using mark⟩

theorem manyScores_large {t : InputTree l} {I : Interval} {a : Nat}
    {hits : Fin l → Prop} (h : ManyScores a I hits t) : AtLeast a (fun u => hits (t u)) := by
  obtain ⟨s,inj,hs⟩ := h
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun j => (hs j).2.2)
  exact ⟨u,fun i j eq => inj i j (site_unique (hu i).1 (eq.symm ▸ (hu j).1)),fun i => (hu i).2⟩

/-- The sparse direction of the all-sets argument once each interval
has its scoring realization. Every large set is then witnessed in
one common accepted joint labeling. -/
theorem simultaneous_scores {r : Nat} {A : Aut l} {V : Type} {t : InputTree l}
    {ρ : A.Assignment} (acc : A.Accepting t ρ) (visible : Fin l → V)
    (I : Fin r → Interval) (free : ForkFree I) (disj : DisjointSources I)
    (hits : Fin r → Fin l → Prop) (a : Nat)
    (patch : ∀ i, Patch A visible t ρ (I i))
    (many : ∀ i, ManyScores a (I i) (hits i) (patch i).letters) :
    ∃ (t' : InputTree l) (ρ' : A.Assignment), A.Accepting t' ρ' ∧
      (∀ u, visible (t' u) = visible (t u)) ∧ ∀ i, AtLeast a (fun u => hits i (t' u)) := by
  obtain ⟨t',ρ',accept,same,agree,_⟩ := patch_accepting acc visible I free disj patch
  exact ⟨t',ρ',accept,same,fun i => manyScores_large
    (manyScores_invariant (many i) (fun u hu => (agree i u hu).1))⟩

end Cost.Prefix
