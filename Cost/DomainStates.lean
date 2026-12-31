import Cost.Limited

/-! States of a nondeterministic parity automaton, Appendix B.
Nonemptiness already supplies a controller generating an accepted tree.
Use that controller at threshold zero and test inclusion in its singleton
language. This avoids enumerating all graphs up to a size bound. -/
namespace Index.Domain
open Factor
open Cost.Prefix (everyTree inhabitedTree inhabitedTree_iff)
open Cost.Prefix.Deactivate (Generator)

variable {l : Nat}

/-- Number the vertices of a generated witness, including unreachable
ones. Equality on controls suffices to number successors. -/
private def numbered {m b k : Nat} (G : Limit.Generator l m b k) :
    Generator l (Limit.Generator.vertices m b k).elems.length :=
  letI : DecidableEq (Fin b → Fin (k+1)) := Listing.decFunc (.fin _)
  let L := Limit.Generator.vertices m b k
  { start := L.code G.root
    next := fun x d => L.code (G.step (L.read x) d)
    label := fun x => G.label (L.read x) }

private theorem numbered_tree {m b k : Nat} (G : Limit.Generator l m b k) :
    (numbered G).tree = G.tree := by
  let L := Limit.Generator.vertices m b k
  have node (u : Addr) : L.read ((numbered G).node u) = u.foldl G.step G.root := by
    induction u using Labeling.snocInd with
    | nil =>
      change L.read (numbered G).start = G.root
      simp only [numbered,Listing.read_code,L]
    | snoc u d ih =>
      rw [Generator.at_child,List.foldl_append,List.foldl_cons,List.foldl_nil,← ih]
      simp only [numbered,Listing.read_code,L]
  funext u
  exact congrArg G.label (node u)

variable (P : Aut l) (q : P.Q)

def fromState : Aut l := { P with initial := fun r => decide (r = q) }

def productive : Bool := inhabitedTree (fromState P q)

theorem productive_iff : productive P q = true ↔ ∃ t, (fromState P q).accepts t :=
  inhabitedTree_iff _

/-- A fixed regular tree available for side branches of access contexts. -/
def witness (h : productive P q = true) :=
  numbered ((Limit.witnesses (everyTree l).free (fromState P q)
    ((Bool.not_eq_true' _).mp h)).get 0)

theorem witness_accepts (h : productive P q = true) :
    (fromState P q).accepts (witness P q h).tree := by
  rw [witness,numbered_tree]
  exact ((Limit.witnesses (everyTree l).free (fromState P q)
    ((Bool.not_eq_true' _).mp h)).good 0).1

theorem witness_generated (h : productive P q = true) :
    ∃ n, Generated (witness P q h).tree n := by
  let G := witness P q h
  exact ⟨_,G.start,G.next,G.label,fun _ => rfl⟩

def varies : Bool :=
  if h : productive P q = true then
    !subsetTest guidableComplement Limit.trees.adapt (fromState P q) (witness P q h).aut
  else false

theorem varies_iff : varies P q = true ↔
    ∃ t s, (fromState P q).accepts t ∧ (fromState P q).accepts s ∧ t ≠ s := by
  unfold varies
  split
  next h =>
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,subset_iff]
    simp only [Generator.singleton]
    constructor
    · intro no
      apply Classical.byContradiction
      intro unique
      apply no
      intro t ok
      exact Classical.byContradiction fun ne =>
        unique ⟨_,_,ok,witness_accepts P q h,ne⟩
    · rintro ⟨t,s,a,b,ne⟩ incl
      exact ne ((incl t a).trans (incl s b).symm)
  next h =>
    exact iff_of_false (by decide)
      (fun ⟨t,_,a,_⟩ => h ((productive_iff P q).mpr ⟨t,a⟩))

theorem singleton_iff (h : productive P q = true) (fixed : varies P q = false)
    (t : InputTree l) :
    (fromState P q).accepts t ↔ t = (witness P q h).tree := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro ne
    exact (Bool.eq_false_iff.mp fixed) ((varies_iff P q).mpr
      ⟨_,_,a,witness_accepts P q h,ne⟩)
  · rintro rfl
    exact witness_accepts P q h

theorem regular_singleton (h : productive P q = true) (fixed : varies P q = false) :
    ∃ t n, Generated t n ∧ ∀ s, (fromState P q).accepts s ↔ s = t := by
  obtain ⟨n,g⟩ := witness_generated P q h
  exact ⟨_,n,g,singleton_iff P q h fixed⟩

end Index.Domain
