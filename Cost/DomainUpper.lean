import Cost.DomainUpperFixed
import Cost.DomainUpperPaths

/-! The two positive implications of Appendix B.

Apply the construction to an actual sublanguage A of P. A run of P
is used for completeness and the machine checks only legality of the
trimmed P transitions. Soundness requires parity of A alone. At a
singleton state the common-tree test lets us finish A on that subtree.
The checked automaton therefore accepts exactly A whenever A ⊆ P and
the specified return test passes. -/
namespace Index.Domain
open Factor Round
open Factor.Odd (pref pref_succ)
variable {l : Nat} (P A : Aut l)

namespace Upper

structure State where
  domain : P.Q
  source : A.Q
  incoming : Bool
  guess : Option A.Q

def states : Listing (State P A) :=
  let L : Listing (P.Q × A.Q × Bool × Option A.Q) :=
    .prod (.fin _) (.prod (.fin _) (.prod .bool (Listing.fin _).option))
  ⟨L.elems.map (fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩),
   fun x => List.mem_map.mpr ⟨(x.domain,x.source,x.incoming,x.guess),L.covers _,rfl⟩⟩

private def valid (p : Nat) : Option Nat → Bool
  | none => true
  | some e => decide (e % 2 = 0 ∧ p ≤ e)

private theorem valid_iff (p : Nat) (c : Option Nat) : valid p c ↔ Bound p c := by
  cases c <;> simp [valid,Bound]

private def passes (c c' : Option Nat) : Bool := c.isNone || decide (c' = c)

private theorem passes_iff (c c' : Option Nat) : passes c c' ↔ Pass c c' := by
  cases c <;> simp [passes,Pass]

variable (wide : Bool)

def color (q : P.Q) (x : A.Q) (k : Bool) (c : Option A.Q) : Nat :=
  if varies P q then paint wide k (A.priority x) (c.map A.priority) else 2

def edge (s r : State P A) : Bool :=
  decide (r.incoming = select (tests P) wide s.domain r.domain) &&
  (!r.incoming || passes (s.guess.map A.priority) (r.guess.map A.priority))

def allowed (a : Fin l) (s x y : State P A) : Bool :=
  (trim P).delta a s.domain x.domain y.domain &&
  A.delta a s.source x.source y.source &&
  (varies P s.domain || compatible P A s.domain s.source) &&
  valid (A.priority s.source) (s.guess.map A.priority) &&
  edge P A wide s x && edge P A wide s y

def build : Aut l where
  states := (states P A).elems.length
  initial i :=
    let s := (states P A).read i
    (trim P).initial s.domain && A.initial s.source
  priority i :=
    let s := (states P A).read i
    color P A wide s.domain s.source s.incoming s.guess
  delta a i j k := allowed P A wide a ((states P A).read i) ((states P A).read j)
    ((states P A).read k)

theorem inside : (build P A wide).inside 1 (if wide then 2 else 1) := by
  intro i
  simp only [build,color]
  split
  · exact paint_range ..
  · split <;> omega

structure Check (t : InputTree l) (ρ : P.Assignment) (σ : A.Assignment)
    (k : Addr → Bool) (c : Addr → Option A.Q) : Prop where
  domain : (trim P).Legal t ρ
  source : A.Legal t σ
  common : ∀ u, varies P (ρ u) = false → compatible P A (ρ u) (σ u)
  bounds : ∀ u, Bound (A.priority (σ u)) ((c u).map A.priority)
  flag : ∀ u b, k (u++[b]) = selected (tests P) wide ρ u b
  steps : ∀ u b, k (u++[b]) → Pass ((c u).map A.priority) ((c (u++[b])).map A.priority)
  fair : ∀ d : Word.Ray, MaxEven (fun i => let u := pref d i
    color P A wide (ρ u) (σ u) (k u) (c u))

private theorem edge_iff (s r : State P A) :
    edge P A wide s r ↔ r.incoming = select (tests P) wide s.domain r.domain ∧
      (r.incoming → Pass (s.guess.map A.priority) (r.guess.map A.priority)) := by
  cases h : r.incoming <;> simp [edge,h,passes_iff]

private theorem allowed_iff (a : Fin l) (s x y : State P A) :
    allowed P A wide a s x y ↔
      (trim P).delta a s.domain x.domain y.domain ∧
      A.delta a s.source x.source y.source ∧
      (varies P s.domain = false → compatible P A s.domain s.source) ∧
      Bound (A.priority s.source) (s.guess.map A.priority) ∧
      edge P A wide s x ∧ edge P A wide s y := by
  cases h : varies P s.domain <;> simp [allowed,h,valid_iff,and_assoc]

theorem build_iff (t : InputTree l) :
    (build P A wide).accepts t ↔ ∃ ρ σ k c, Check P A wide t ρ σ k c := by
  constructor
  · rintro ⟨r,⟨init,step⟩,fair⟩
    let s u := (states P A).read (r u)
    have go (u) := (allowed_iff P A wide (t u) (s u) (s (u++[false])) (s (u++[true]))).mp (step u)
    have next (u b) := (edge_iff P A wide (s u) (s (u++[b]))).mp (by
      cases b
      · exact (go u).2.2.2.2.1
      · exact (go u).2.2.2.2.2)
    have root : (trim P).initial (s []).domain ∧ A.initial (s []).source := Bool.and_eq_true_iff.mp init
    exact ⟨fun u => (s u).domain,fun u => (s u).source,fun u => (s u).incoming,
      fun u => (s u).guess,⟨root.1,fun u => (go u).1⟩,⟨root.2,fun u => (go u).2.1⟩,
      fun u => (go u).2.2.1,fun u => (go u).2.2.2.1,fun u b => (next u b).1,
      fun u b => (next u b).2,fair⟩
  · rintro ⟨ρ,σ,k,c,check⟩
    let s (u) : State P A := ⟨ρ u,σ u,k u,c u⟩
    obtain ⟨r,read⟩ := Classical.axiomOfChoice (fun u => (states P A).onto (s u))
    refine ⟨r,⟨?_,?_⟩,?_⟩
    · simp only [build,read,Bool.and_eq_true]
      exact ⟨check.domain.1,check.source.1⟩
    · intro u
      simp only [build,read]
      have next (b) := (edge_iff P A wide (s u) (s (u++[b]))).mpr ⟨check.flag u b,check.steps u b⟩
      exact (allowed_iff ..).mpr ⟨check.domain.2 u,check.source.2 u,check.common u,check.bounds u,
        next false,next true⟩
    · intro d
      simp only [build,read]
      exact check.fair d

private theorem variable_run {t : InputTree l} {ρ : P.Assignment}
    (legal : (trim P).Legal t ρ) (u : Addr) (v : varies P (ρ u)) :
    (tests P).schema.V (ρ u) :=
  Bool.and_eq_true_iff.mpr ⟨(trim_step P (legal.2 u)).1,v⟩

/-- An accepted run of the compiled automaton always suffices for A,
independently of the test result and any language inclusion. -/
theorem sound (t : InputTree l) (ok : (build P A wide).accepts t) : A.accepts t := by
  obtain ⟨ρ,σ,k,c,check⟩ := (build_iff P A wide t).mp ok
  apply finish check.domain check.source check.common
  intro d v
  have E (i) : k (pref d (i+1)) = selected (tests P) wide ρ (pref d i) (d i) := by
    rw [pref_succ,check.flag]
  apply paint_sound (wide := wide) (k := fun i => k (pref d i))
    (c := fun i => (c (pref d i)).map A.priority)
  · intro h
    have leg : (tests P).schema.Legal ρ := by
      intro u
      exact List.any_eq_true.mpr ⟨_,List.mem_finRange _,check.domain.2 u⟩
    have live (i) := variable_run P check.domain _ (v i)
    simpa only [E,h] using inside_tail (tests P) leg live
  · exact fun i => check.bounds _
  · intro i
    rw [pref_succ]
    exact check.steps _ _
  · simpa only [color,v,↓reduceIte] using check.fair d

private def incoming (K : Edges) (u : Addr) :=
  match u.reverse with
  | [] => true
  | d :: v => K v.reverse d

private theorem incoming_child (K : Edges) (u : Addr) (b : Bool) :
    incoming K (u++[b]) = K u b := by simp [incoming,List.reverse_append]

theorem complete (h : hypothesis (tests P) wide) (t : InputTree l)
    (dom : P.accepts t) (ok : A.accepts t) : (build P A wide).accepts t := by
  obtain ⟨ρ,hρ⟩ := dom
  obtain ⟨σ,hσ⟩ := ok
  let K := selected (tests P) wide ρ
  obtain ⟨c,bounds,pass,hits⟩ := commitments A.priority σ K
  have legal := ((trim_run P ρ).mpr hρ).1
  refine (build_iff P A wide t).mpr ⟨ρ,σ,incoming K,c,legal,hσ.1,?_,bounds,incoming_child K,?_,?_⟩
  · intro u _
    exact (compatible_iff ..).mpr ⟨_,⟨_,subtree P hρ u⟩,⟨_,subtree A hσ u⟩⟩
  · intro u b
    rw [incoming_child]
    exact pass u b
  · intro d
    by_cases v : ∀ i, varies P (ρ (pref d i)) = true
    · have a := tests_below P hρ []
      have unique : UniqueTail K d :=
        unique_tail (tests P) wide h (ρ := ρ) a.1 a.2 (fun i => variable_run P legal _ (v i))
      have often := hits d unique (hσ.2 d)
      simp only [color,v,↓reduceIte]
      apply paint_accept (k := fun i => incoming K (pref d i)) _ often
      obtain ⟨N,only⟩ := unique
      refine ⟨N,fun i hi => ?_⟩
      dsimp only
      rw [pref_succ,incoming_child]
      exact (only i hi _).mpr rfl
    · obtain ⟨N,fixed⟩ := Classical.not_forall.mp v
      have tail (i) (hi : N ≤ i) : varies P (ρ (pref d i)) = false := by
        induction hi with
        | refl => exact Bool.eq_false_iff.mpr fixed
        | step _ ih => rw [pref_succ]; exact fixed_child legal _ ih _
      refine ⟨2,rfl,?_,N,?_⟩
      · intro j
        exact ⟨max j N,Nat.le_max_left _ _,by simp [color,tail _ (Nat.le_max_right j N)]⟩
      · intro i hi
        simp [color,tail i hi]

/-- For an arbitrary A first form the intersection. This enforces
rejection outside P as well. -/
theorem build_meet (h : hypothesis (tests P) wide) (t : InputTree l) :
    (build P (meet P A) wide).accepts t ↔ P.accepts t ∧ A.accepts t := by
  rw [← meet_iff]
  exact ⟨sound _ _ _ _,fun a => complete _ _ wide h t ((meet_iff P A t).mp a).1 a⟩

theorem every (h : hypothesis (tests P) wide) : Every P 1 (if wide then 2 else 1) := by
  intro X sub
  exact ⟨build P X wide,inside _ _ _,fun t =>
    ⟨sound _ _ _ _,fun a => complete P X wide h t (sub _ a) a⟩⟩

end Upper

/-- Without a double even return every regular sublanguage admits [1,3]. -/
theorem noDouble_every (h : (tests P).noDouble) : Every P 1 2 :=
  Upper.every P true h

/-- Without a mixed return every regular sublanguage admits [1,2]. -/
theorem noMixed_every (h : (tests P).noMixed) : Every P 1 1 :=
  Upper.every P false h

end Index.Domain
