import Cost.DomainSingleton
import Index.Lineage

/-! Compactness and the singleton even index in Appendix B.
The depth cuts used here are cofinal among all finite sets of addresses.
We use compactness both on inputs and on finite annotations of inputs. -/
namespace Index.Domain
open Factor Round

variable {α : Type} {l lo : Nat}

/-- Agreement at the first n levels, including the root when n > 0. -/
def Agree (s t : Addr → α) (n : Nat) : Prop :=
  ∀ u, u.length < n → s u = t u

def Accumulation (D : Aut l) (t : InputTree l) : Prop :=
  ∀ n, ∃ s, D.accepts s ∧ Agree s t n ∧ s ≠ t

def Closed (D : Aut l) : Prop := ∀ t, Accumulation D t → D.accepts t

private def levels : Nat → List Addr
  | 0 => []
  | n+1 => [] :: ((levels n).map (false :: ·) ++ (levels n).map (true :: ·))

private theorem levels_mem (n : Nat) (u : Addr) (hu : u.length < n) :
    u ∈ levels n := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    cases u with
    | nil => simp [levels]
    | cons d u =>
      have mem := ih u (Nat.lt_of_succ_lt_succ hu)
      cases d <;> simp [levels,mem]

private theorem thin (L : Listing α) (s : Nat → Addr → α) (us : List Addr)
    {p : Nat → Prop} (inf : Often p) :
    ∃ r : Nat → Prop, Often r ∧ (∀ i, r i → p i) ∧
      ∀ i j, r i → r j → ∀ u ∈ us, s i u = s j u := by
  induction us with
  | nil => exact ⟨p,inf,fun _ => id,by simp⟩
  | cons u us ih =>
    obtain ⟨r,hr,sub,e⟩ := ih
    obtain ⟨a,_,ha⟩ := Selection.often_finite (xs := L.elems)
      (p := fun a i => r i ∧ s i u = a) (by
        intro n
        obtain ⟨i,hi,ok⟩ := hr n
        exact ⟨i,hi,_,L.covers _,ok,rfl⟩)
    refine ⟨_,ha,fun i h => sub i h.1,?_⟩
    intro i j hi hj v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hi.2.trans hj.2.symm
    · exact e i j hi.1 hj.1 _ hv

/-- Some tree of labels agrees at every given finite depth with
arbitrarily late members of the sequence. -/
theorem compact (L : Listing α) (s : Nat → Addr → α) :
    ∃ t, ∀ n, Often (fun i => Agree (s i) t n) := by
  let I := {p : Nat → Prop // Often p}
  let refineAt (n : Nat) (p : I) := thin L s (levels n) p.property
  let seq : Nat → I := Nat.rec ⟨fun _ => True,fun n => ⟨n,Nat.le_refl _,trivial⟩⟩
    fun n p => ⟨(refineAt (n+1) p).choose,(refineAt (n+1) p).choose_spec.1⟩
  have sub {i n m} (le : n ≤ m) (hi : (seq m).val i) : (seq n).val i := by
    induction le with
    | refl => exact hi
    | @step m _ ih => exact ih ((refineAt (m+1) (seq m)).choose_spec.2.1 i hi)
  let pick (n : Nat) := ((seq n).property 0).choose
  refine ⟨fun u => s (pick (u.length+1)) u,?_⟩
  intro n k
  obtain ⟨i,hi,h⟩ := (seq n).property k
  refine ⟨i,hi,?_⟩
  intro u hu
  exact (refineAt (u.length+1) (seq u.length)).choose_spec.2.2 i _
    (sub hu h) (((seq (u.length+1)).property 0).choose_spec.2) u
    (levels_mem _ u (Nat.lt_succ_self _))

variable (D : Aut l)

private theorem distinct_inputs (inf : ¬FiniteLanguage D) :
    ∃ s : Nat → InputTree l, (∀ i, D.accepts (s i)) ∧ ∀ i j, i < j → s i ≠ s j := by
  have extra (xs : List (InputTree l)) : ∃ t, D.accepts t ∧ t ∉ xs := by
    apply Classical.byContradiction
    exact fun no => inf ⟨xs,fun t h => Classical.byContradiction fun ne => no ⟨t,h,ne⟩⟩
  let xs : Nat → List (InputTree l) := Nat.rec [] fun _ ys => (extra ys).choose :: ys
  let s (n : Nat) := (extra (xs n)).choose
  have mem (i j : Nat) (lt : i < j) : s i ∈ xs j := by
    induction lt with
    | refl => exact List.mem_cons_self
    | step _ ih => exact List.mem_cons_of_mem _ ih
  refine ⟨s,fun i => (extra (xs i)).choose_spec.1,?_⟩
  intro i j lt e
  exact (extra (xs j)).choose_spec.2 (show s j ∈ xs j from e ▸ mem i j lt)

theorem infinite_iff : ¬FiniteLanguage D ↔ ∃ t, Accumulation D t := by
  constructor
  · intro inf
    obtain ⟨s,ok,ne⟩ := distinct_inputs D inf
    obtain ⟨t,hit⟩ := compact (.fin l) s
    refine ⟨t,fun n => ?_⟩
    obtain ⟨i,_,hi⟩ := hit n 0
    by_cases h : s i = t
    · obtain ⟨j,hj,e⟩ := hit n (i+1)
      exact ⟨_,ok j,e,fun eq => ne i j hj (h.trans eq.symm)⟩
    exact ⟨_,ok i,hi,h⟩
  · rintro ⟨t,h⟩ ⟨xs,cover⟩
    obtain ⟨s,_,often⟩ := Selection.often_finite (xs := xs)
      (p := fun s n => Agree s t n ∧ s ≠ t) (by
        intro n
        obtain ⟨s,ok,e,ne⟩ := h n
        exact ⟨n,Nat.le_refl _,s,cover _ ok,e,ne⟩)
    obtain ⟨_,_,_,ne⟩ := often 0
    apply ne
    funext u
    obtain ⟨_,hu,e,_⟩ := often (u.length+1)
    exact e u hu

theorem even_closed (even : lo % 2 = 0) (idx : HasIndex D lo 0) : Closed D := by
  obtain ⟨B,range,e⟩ := idx
  intro t h
  have approx (n : Nat) : ∃ ρ : B.Assignment, ∃ s, B.Legal s ρ ∧ Agree s t n := by
    obtain ⟨s,ok,eq,_⟩ := h n
    obtain ⟨ρ,leg,_⟩ := (e s).mpr ok
    exact ⟨ρ,s,leg,eq⟩
  obtain ⟨σ,hs⟩ := Classical.axiomOfChoice approx
  obtain ⟨ρ,hit⟩ := compact (.fin B.states) σ
  apply (e t).mp
  refine ⟨ρ,⟨?_,?_⟩,?_⟩
  · obtain ⟨i,_,eq⟩ := hit 1 0
    obtain ⟨_,leg,_⟩ := hs i
    rw [← eq [] (by decide)]
    exact leg.1
  · intro u
    obtain ⟨i,hi,eq⟩ := hit (u.length+2) (u.length+1)
    obtain ⟨s,leg,a⟩ := hs i
    rw [← a u hi,← eq u (by omega),← eq (u++[false]) (by simp),
        ← eq (u++[true]) (by simp)]
    exact leg.2 u
  · have const (q : B.Q) : B.priority q = lo := Nat.le_antisymm (range q).2 (range q).1
    exact fun _ => ⟨lo,even,fun n => ⟨n,Nat.le_refl _,const _⟩,0,fun _ _ => (range _).2⟩

end Index.Domain
