import Cost.LimitedCodeGuard

/-! A fixed candidate bound for an open EAEA formula can be checked
by one inclusion test between two ordinary sublevel languages. -/
namespace Cost.Computation
open Pilot Pilot.Finite Syntax Limit
open scoped Classical
variable {X : Type 1} {e : X → Store} {n : Nat} {k b : X → Nat}

/-- If some input has a finite value exceeding b, the positive
sentence bound supplies a computable c witnessing this. No code
for the auxiliary sentence has to be produced by the machine. -/
theorem limitedAt_test (p : ∀ i, Formula Empty (k i))
    (order : ∀ i, Blocks.InOrder positiveOrder (p i))
    (arity : Builds e n k) (input : Builds e n (fun i => code (p i))) (cap : Builds e n b) :
    Judges e n (fun i => LimitedAt (p i) (b i)) := by
  have w := Size.weightF_major p input
  have factor := ((constant 6).mul cap).add (constant 9)
  have size := ((((major factor).mul w).add (major (constant 3))).add w).add (major arity)
  obtain ⟨c,hc,cut⟩ := Size.positive (fun i => witness (p i) (b i))
    (fun i => witness_order _ _ (order i)) (size.mono (fun _ => witness_size ..))
  apply (point_test p p input input hc cap).congr
  intro i
  constructor
  · rintro check t ⟨d,h⟩
    apply Classical.byContradiction
    intro no
    have yes := (cut i).mp ⟨d,(witness_iff ..).mpr ⟨t,no,h⟩⟩
    obtain ⟨u,bad,good⟩ := (witness_iff ..).mp yes
    exact bad (check u good)
  · exact fun h t g => h t ⟨_,g⟩

def limitedQuery (l : List Bool) (z b : Nat) :=
  ∃ (j : Nat) (p : Formula Empty j), openCode p = z ∧ Blocks.InOrder l p ∧ LimitedAt p b

theorem limitedQuery_code {j : Nat} {p : Formula Empty j} {l : List Bool}
    (h : Blocks.InOrder l p) (a : Nat) : limitedQuery l (openCode p) a ↔ LimitedAt p a := by
  constructor
  · rintro ⟨k,q,eq,_,g⟩
    obtain ⟨rfl,u⟩ := pair_eq.mp eq
    exact code_inj u ▸ g
  · exact fun g => ⟨_,p,rfl,h,g⟩

theorem limitedQuery_machine {l : List Bool} (sub : l.Sublist positiveOrder) :
    Machine.Decides (fun z _ a => limitedQuery l z a) := by
  apply decide3
  intro Y d m z j a hz _ ha
  apply open_test l hz _ (fun i ⟨j,p,g,h,_⟩ => ⟨j,p,g,h⟩)
  intro Z D r u inc j p ord arity input eq
  apply (limitedAt_test p (fun i => Blocks.include_order sub _ (ord i)) arity input (inc ha)).congr
  intro i
  rw [← eq,limitedQuery_code (ord i)]

theorem limitedFragment_sigma {l : List Bool} (sub : l.Sublist positiveOrder) :
    Machine.SigmaOne (limitedFragment l) := by
  refine ⟨_,limitedQuery_machine sub,fun z => ?_⟩
  exact ⟨fun ⟨j,p,eq,h,a,g⟩ => ⟨a,j,p,eq,h,g⟩,
    fun ⟨a,j,p,eq,h,g⟩ => ⟨j,p,eq,h,a,g⟩⟩

end Cost.Computation
