import PilotSearch

/-! Uniform semantic complementation on arbitrary numbered input tables.
The observer gives bounds only. Coverage is tested by looking for a
regular tree missed by *both* tables. Then bounded search gives a table
for the exact complement, independently of the observer's numbering. -/
namespace Cost.Computation
open Index Pilot Pilot.Finite
open scoped Classical

variable {X : Type 1} {e : X → Store} {n : Nat} {l : X → Nat}
    {A B : ∀ x, Table (l x)}

theorem cover (ta : Builds e n (fun x => table (A x)))
    (tb : Builds e n (fun x => table (B x))) :
    Judges e n (fun x => ∀ t, (A x).accepts t ∨ (B x).accepts t) := by
  let CA x := guidableComplement.build (A x).read
  let CB x := guidableComplement.build (B x).read
  have a : Major e n (fun x => (CA x).states) :=
    (major (comp_builds (alphabet ta) (countStates ta) ta)).mono
      (fun x => comp_le (A x).read (color_bound _))
  have b : Major e n (fun x => (CB x).states) :=
    (major (comp_builds (alphabet tb) (countStates tb) tb)).mono
      (fun x => comp_le (B x).read (color_bound _))
  obtain ⟨k,build,le⟩ := Major.ternary bound bound_builds (major (alphabet ta)) a b
  let check (x : X) (g : Graph (l x) (k x)) := accepts (A x) g || accepts (B x) g
  have ok : Tests e n (fun x => (graphs (l x) (k x)).elems.all (check x)) := by
    apply everyTest _ (fun _ => Graph.code) _ (graph_codes (alphabet ta) build)
    intro Y d m p h g i
    exact Tests.either (member _ g (h ta) i (h build)) (member _ g (h tb) i (h build))
  apply judge ok
  intro x
  simp only [List.all_eq_true,check,Bool.or_eq_true,accepts_iff]
  constructor
  · intro test t
    apply Classical.byContradiction
    intro miss
    have sa (s) : (CA x).accepts s ↔ ¬ (A x).accepts s := by
      simp [CA,guidableComplement.correct,Table.accepts_iff]
    have sb (s) : (CB x).accepts s ↔ ¬ (B x).accepts s := by
      simp [CB,guidableComplement.correct,Table.accepts_iff]
    obtain ⟨g,i,j⟩ := small_le (CA x) (CB x) ((sa t).mpr (fun z => miss (.inl z)))
      ((sb t).mpr (fun z => miss (.inr z))) (le x)
    exact (test g (Listing.covers _ _)).elim ((sa _).mp i) ((sb _).mp j)
  · exact fun h g _ => h g.tree

theorem complement (ta : Builds e n (fun x => table (A x))) :
    ∃ B : ∀ x, Table (l x), Builds e n (fun x => table (B x)) ∧
      ∀ x t, (B x).accepts t ↔ ¬ (A x).accepts t := by
  let w x := comp (l x) (A x).states (table (A x))
  let C x := guidableComplement.build (A x).read
  let P (x : X) (T : Table (l x)) := ∀ t, T.accepts t ↔ ¬ (A x).accepts t
  have witness (x : X) : ∃ T : Table (l x), T.states = (C x).states ∧ T.inside 0 (w x) ∧ P x T := by
    refine ⟨Table.write (C x),rfl,?_,?_⟩
    · change (Table.write (C x)).read.inside 0 (w x)
      rw [Table.read_write]
      exact fun q => ⟨Nat.zero_le _,by rw [Nat.zero_add]; exact comp_color _ (color_bound (A x)) q⟩
    · intro t
      simp [← Table.accepts_iff,Table.read_write,C,guidableComplement.correct]
  have h : Solves e n (fun x T => T.inside 0 (w x) ∧ P x T) := by
    apply Pilot.Finite.search (alphabet ta) (constant 0)
      (comp_builds (alphabet ta) (countStates ta) ta)
      ((major (comp_builds (alphabet ta) (countStates ta) ta)).mono
        (fun x => comp_le (A x).read (color_bound _))) P
    · intro Y d m p a T t
      apply ((disjoint t (a ta)).and (cover t (a ta))).congr
      intro y
      exact ⟨fun g u => ⟨g.1 u,fun no => (g.2 u).resolve_right no⟩,
        fun g => ⟨fun u => (g u).mp,fun u => Decidable.byCases (fun r => .inr r) (fun n => .inl ((g u).mpr n))⟩⟩
    · exact fun _ _ _ eq g t => (eq t).trans (g t)
    · exact fun x _ => witness x
  obtain ⟨f,b,h⟩ := h
  have yes (x) : ∃ T : Table (l x), P x T ∧ f x = table T + 1 := by
    rcases h x with ⟨_,bad⟩|⟨T,⟨_,ok⟩,eq⟩
    · obtain ⟨T,_,z⟩ := witness x
      exact False.elim (bad ⟨T,z⟩)
    · exact ⟨T,ok,eq⟩
  obtain ⟨B,hB⟩ := Classical.axiomOfChoice yes
  exact ⟨B,b.pred.congr (by intro x; rw [(hB x).2]; rfl),fun x => (hB x).1⟩

end Cost.Computation
