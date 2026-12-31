import Cost.DomainAccess
import Cost.Union
import Index.Boundary

/-! Domain formulation of the index problem, the odd singleton
criterion, and synthesis in the finite-domain case. -/
namespace Index.Domain
open Factor
open Cost.Prefix (inhabitedTree inhabitedTree_iff regular_basis)
open Cost.Prefix.Deactivate (Generator)
open Cost.Reg (union union_iff)
variable {l : Nat} (D A : Aut l) {lo w : Nat}

def Every (lo w : Nat) :=
  ∀ X : Aut l, (∀ t, X.accepts t → D.accepts t) → HasIndex X lo w

def meet := guidableComplement.build (union (guidableComplement.build D) (guidableComplement.build A))

theorem meet_iff (t : InputTree l) : (meet D A).accepts t ↔ D.accepts t ∧ A.accepts t := by
  simp only [meet,guidableComplement.correct,union_iff,not_or,Classical.not_not]

theorem every_iff : Every D lo w ↔
    ∀ A : Aut l, ∃ B : Aut l, B.inside lo w ∧ ∀ t, B.accepts t ↔ D.accepts t ∧ A.accepts t := by
  constructor
  · intro h A
    obtain ⟨B,r,e⟩ := h (meet D A) (fun t a => ((meet_iff D A t).mp a).1)
    exact ⟨B,r,fun t => (e t).trans (meet_iff D A t)⟩
  · intro h A sub
    obtain ⟨B,r,e⟩ := h A
    exact ⟨B,r,fun t => (e t).trans (and_iff_right_of_imp (sub t))⟩

def synthesize (lo w : Nat) := Algorithms.reindex (meet D A) lo w

theorem synthesize_spec (h : Every D lo w) :
    ∃ B, synthesize D A lo w = some B ∧ B.inside lo w ∧
      ∀ t, B.accepts t ↔ D.accepts t ∧ A.accepts t := by
  have spec := Algorithms.reindex_spec (meet D A) lo w
  unfold synthesize
  cases e : Algorithms.reindex (meet D A) lo w with
  | none =>
    rw [e] at spec
    exact (spec (h _ (fun t a => ((meet_iff D A t).mp a).1))).elim
  | some B =>
    rw [e] at spec
    exact ⟨B,rfl,spec.1,fun t => (spec.2 t).trans (meet_iff D A t)⟩

theorem odd_criterion (odd : lo % 2 = 1) :
    Every D lo 0 ↔ inhabitedTree D = false := by
  rw [Bool.eq_false_iff,ne_eq,inhabitedTree_iff]
  constructor
  · rintro h ⟨t,a⟩
    obtain ⟨B,r,e⟩ := h D (fun _ => id)
    exact (odd_singleton (X := D) (Y := empty l) odd).mp
      ⟨B,r,fun t => (e t).mpr,fun t _ => empty_iff t⟩ t a
  · intro no X sub
    exact ⟨empty l,fun q => Fin.elim0 q,fun t =>
      iff_of_false (empty_iff t) (fun a => no ⟨_,sub t a⟩)⟩

def FiniteLanguage := ∃ xs : List (InputTree l), ∀ t, D.accepts t → t ∈ xs

private theorem union_inside (a : D.inside lo w) (b : A.inside lo w) :
    (union D A).inside lo w := by
  intro q
  simp only [union]
  cases (Cost.Reg.sum D A).read q with
  | inl x => exact a x
  | inr x => exact b x

private def single {n : Nat} (G : Generator l n) (p : Nat) :=
  { G.aut with priority := fun _ => p }

private theorem single_iff {n : Nat} (G : Generator l n) (even : lo % 2 = 0) (t : InputTree l) :
    (single G lo).accepts t ↔ t = G.tree := by
  rw [← G.singleton t]
  constructor
  · rintro ⟨ρ,leg,_⟩
    exact ⟨ρ,leg,fun _ => ⟨0,rfl,fun k => ⟨k,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩⟩
  · rintro ⟨ρ,leg,_⟩
    exact ⟨ρ,leg,fun _ => ⟨lo,even,fun k => ⟨k,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩⟩

private theorem finite_index (even : lo % 2 = 0) (n : Nat) (xs : List (InputTree l))
    (small : xs.length ≤ n) (cover : ∀ t, D.accepts t → t ∈ xs) :
    HasIndex D lo 0 := by
  classical
  induction n generalizing D xs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    exact ⟨empty l,fun q => Fin.elim0 q,fun t => iff_of_false (empty_iff t)
      (fun a => by simpa [e] using cover t a)⟩
  | succ n ih =>
    by_cases nonempty : ∃ t, D.accepts t
    · obtain ⟨t,m,acc,r,d,a,h⟩ := regular_basis D nonempty
      let G : Generator l m := ⟨r,d,a⟩
      have eq : G.tree = t := funext h
      let R := meet D (guidableComplement.build G.aut)
      have rest (s) : R.accepts s ↔ D.accepts s ∧ s ≠ t := by
        unfold R
        rw [meet_iff,guidableComplement.correct,G.singleton,eq]
      have size : (xs.erase t).length ≤ n := by
        rw [List.length_erase_of_mem (cover t acc)]
        omega
      obtain ⟨B,range,e⟩ := ih R _ size (fun s ok =>
        (List.mem_erase_of_ne ((rest s).mp ok).2).mpr (cover _ ((rest s).mp ok).1))
      refine ⟨union (single G lo) B,union_inside _ _ (fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩)
        range,?_⟩
      intro s
      rw [union_iff,single_iff G even,eq,e,rest]
      exact ⟨fun h => h.elim (fun hs => hs.symm ▸ acc) And.left,
        fun hs => (Classical.em (s = t)).imp_right fun ne => ⟨hs,ne⟩⟩
    · exact ⟨empty l,fun q => Fin.elim0 q,fun t => iff_of_false (empty_iff t)
        (fun a => nonempty ⟨_,a⟩)⟩

theorem finite_every (even : lo % 2 = 0) (fin : FiniteLanguage D) : Every D lo 0 := by
  obtain ⟨xs,cover⟩ := fin
  intro X sub
  exact finite_index X even xs.length xs (Nat.le_refl _) (fun t a => cover t (sub t a))

end Index.Domain
