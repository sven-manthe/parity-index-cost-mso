import Cost.DomainAssemble

/-! Any bad branch must traverse cell after cell. The maxima on
successive segments are the maxima of the two original returns. -/
namespace Index.Domain.Lower
open Factor Challenge
open Factor.Odd (pref pref_succ)
variable {l : Nat} {P : Aut l} {q : P.Q}

def Admissible (mix : Bool) (p : Paint) :=
  ∀ δ : Word.Ray, mix = true → (∀ i, p (pref δ i) ≠ 0) → ∃ n, ∀ i ≥ n, δ i = false

def Allowed (C : Split P q) (mix : Bool) :=
  C.peak false % 2 = 0 ∧ (mix = false → C.peak true % 2 = 0)

private theorem constant_tail {f : Nat → Nat} {e N : Nat} (par : e % 2 = 0)
    (tail : ∀ i ≥ N, f i = e) : MaxEven f :=
  ⟨e,par,fun n => ⟨N+n,by omega,tail _ (by omega)⟩,N,fun i hi => Nat.le_of_eq (tail i hi)⟩

private theorem peak_fair {C : Split P q} {mix : Bool} (allow : Allowed C mix)
    (d : Word.Ray) (h : mix = true → ∃ n, ∀ i ≥ n, d i = false) :
    MaxEven (fun i => C.peak (d i)) := by
  by_cases a : ∃ n, ∀ i ≥ n, d i = false
  · obtain ⟨n,t⟩ := a
    exact constant_tail (N := n) allow.1 (fun i hi => congrArg C.peak (t i hi))
  have even := allow.2 (by cases mix; rfl; exact (a (h rfl)).elim)
  by_cases b : ∃ n, ∀ i ≥ n, d i = true
  · obtain ⟨n,t⟩ := b
    exact constant_tail (N := n) even (fun i hi => congrArg C.peak (t i hi))
  simp only [not_exists,Classical.not_forall,Bool.not_eq_false,Bool.not_eq_true] at a b
  rcases Nat.le_total (C.peak false) (C.peak true) with le|le
  · refine ⟨_,even,fun n => ?_,0,fun i _ => ?_⟩
    · obtain ⟨i,hi,e⟩ := a n
      exact ⟨i,hi,congrArg C.peak e⟩
    · dsimp only; cases d i; exact le; exact Nat.le_refl _
  · refine ⟨_,allow.1,fun n => ?_,0,fun i _ => ?_⟩
    · obtain ⟨i,hi,e⟩ := b n
      exact ⟨i,hi,congrArg C.peak e⟩
    · dsimp only; cases d i; exact Nat.le_refl _; exact le

theorem Code.done {C : Split P q} {mix : Bool} {p : Paint} {tag : Nat → Piece P}
    (E : Code C p tag) (allow : Allowed C mix) (adm : Admissible mix p) :
    Done P q (E.g []) := by
  refine ⟨E.root _,fun n => E.safe n _,fun δ => ?_⟩
  apply Classical.byContradiction
  intro bad
  have b : Bad P (E.g []) δ := bad
  let R := C.route []
  have all := R.through δ (p := p) rfl (by
    intro a live v
    refine ⟨fun z => b.avoid (q := q) v (by rw [E.enter live]; exact E.stop z),?_⟩
    exact C.cell_follow (s := kids (tag 0) p E.g a) b v (E.ok (p a))
      ((E.enter live).trans (E.eq a)))
  have recs : (R.cuts (R.readRay δ)).Records (fun i => pr P (E.g []) (pref δ i))
      (fun i => C.peak (R.readRay δ i)) := by
    intro i
    exact (E.high (all i).1 _).segment (all i).2.1 (by
      have e := (all (i+1)).2.1
      unfold Visits at e
      simpa only [pref_succ,Route.child,Route.cuts] using e)
  exact bad (recs.fair.mpr (peak_fair allow _ (fun h => adm _ h (fun i => (all i).2.2))))

end Index.Domain.Lower
