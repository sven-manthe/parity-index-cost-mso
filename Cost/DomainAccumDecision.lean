import Cost.DomainAccum

/-! Effective obstruction and decision for the even singleton case of
Appendix B. The obstruction is the same at every even priority. -/
namespace Index.Domain
open Factor
open Cost.Prefix (inhabitedTree inhabitedTree_iff)
open Cost.Prefix.Deactivate (Generator)

variable {l lo : Nat} (D : Aut l)

private theorem witness_initial (q : D.Q) (i : D.initial q) (h : productive D q) :
    D.accepts (witness D q h).tree := by
  obtain ⟨ρ,ok⟩ := witness_accepts D q h
  have root : ρ [] = q := root_state D ok
  exact ⟨ρ,⟨root.symm ▸ i,ok.1.2⟩,ok.2⟩

private theorem initial_productive (yes : inhabitedTree D) :
    ∃ q, (D.initial q && productive D q) = true := by
  obtain ⟨t,ρ,h⟩ := (inhabitedTree_iff D).mp yes
  exact ⟨ρ [],Bool.and_eq_true_iff.mpr ⟨h.1.1,at_node D h []⟩⟩

private def pack {n : Nat} (G : Generator l n) (h : D.accepts G.tree) :
    {g : Σ n, Generator l n // D.accepts g.2.tree} := ⟨⟨_,G⟩,h⟩

/-- Choose an initial productive state and compute a generator there. -/
def generatedMember (yes : inhabitedTree D) :
    {g : Σ n, Generator l n // D.accepts g.2.tree} :=
  let q := Limit.pick (.fin D.states) (fun q => D.initial q && productive D q)
    (initial_productive D yes)
  let init := Bool.and_eq_true_iff.mp q.property
  pack D (witness D q.val init.2) (witness_initial D q.val init.1 init.2)

def accumulationPoint (h : finiteTest D = false) :
    {g : Σ n, Generator l n // Accumulation D g.2.tree} :=
  let m := generatedMember (accumulation D) (Bool.not_eq_false' _ |>.mp h)
  ⟨m.val,(accumulation_iff D _).mp m.property⟩

def evenObstruction (h : finiteTest D = false) :=
  meet D (guidableComplement.build (accumulationPoint D h).val.2.aut)

theorem evenObstruction_iff (h : finiteTest D = false) (t : InputTree l) :
    (evenObstruction D h).accepts t ↔
      D.accepts t ∧ t ≠ (accumulationPoint D h).val.2.tree := by
  rw [evenObstruction,meet_iff,guidableComplement.correct,Generator.singleton]

theorem evenObstruction_not_closed (h : finiteTest D = false) :
    ¬Closed (evenObstruction D h) := by
  intro closed
  let m := accumulationPoint D h
  have limit : Accumulation (evenObstruction D h) m.val.2.tree := by
    intro n
    obtain ⟨s,ok,eq,ne⟩ := m.property n
    exact ⟨s,(evenObstruction_iff D h s).mpr ⟨ok,ne⟩,eq,ne⟩
  exact ((evenObstruction_iff D h _).mp (closed _ limit)).2 rfl

theorem evenObstruction_spec (h : finiteTest D = false) :
    (∀ t, (evenObstruction D h).accepts t → D.accepts t) ∧
    ∀ p, p % 2 = 0 → ¬HasIndex (evenObstruction D h) p 0 :=
  ⟨fun t ok => ((evenObstruction_iff D h t).mp ok).1,
   fun _ even idx => evenObstruction_not_closed D h (even_closed _ even idx)⟩

theorem even_criterion (even : lo % 2 = 0) :
    Every D lo 0 ↔ FiniteLanguage D := by
  refine ⟨fun h => (finiteTest_iff D).mp ?_,finite_every D even⟩
  cases e : finiteTest D with
  | true => rfl
  | false =>
    obtain ⟨sub,no⟩ := evenObstruction_spec D e
    exact (no lo even (h _ sub)).elim

def singletonTest (lo : Nat) :=
  if lo % 2 = 0 then finiteTest D else !(inhabitedTree D)

theorem singletonTest_iff (lo : Nat) : singletonTest D lo = true ↔ Every D lo 0 := by
  unfold singletonTest
  split
  next even => rw [even_criterion D even,finiteTest_iff]
  next odd => rw [odd_criterion D (show lo % 2 = 1 by omega),Bool.not_eq_true']

end Index.Domain
