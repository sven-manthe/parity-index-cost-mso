import Index.OddRestrict
import Index.Optimized
import Index.Run

/-! Simultaneous spoiling at a greatest odd target.

The fixed-cap reduction is `step`, and `optimized` specializes it to
the memory and correction of `Optimized.SectionSpoiling`. See the
greatest odd step in `../../index-review-ranks39.md`.
-/
namespace Index.Factor.Odd

variable {G : Game} {t : Tree G} {b h m : Nat} {x₀ : Pos G}

private theorem lower_width {a : Offer G} (low : ¬ Top a) : 0 < G.width := by
  unfold Top at low
  have := a.2.isLt
  omega

private theorem cut_aux (P : Nat → Prop) (n : Nat) (tail : ∀ i ≥ n, ¬ P i) :
    ∃ k, (k = 0 ∨ ∃ l, k = l+1 ∧ P l) ∧ ∀ i ≥ k, ¬ P i := by
  induction n with
  | zero => exact ⟨0,.inl rfl,tail⟩
  | succ n ih =>
    by_cases h : P n
    · exact ⟨n+1,.inr ⟨n,rfl,h⟩,tail⟩
    · apply ih
      intro i hi
      by_cases e : i = n
      · exact e.symm ▸ h
      · exact tail i (by omega)

/-- On any accepting infinite play the suffix after the last reset
exists, with the whole stream as suffix if there was no reset. -/
theorem cut {π : Nat → Step G} (odd : (G.lo + G.width) % 2 = 1) (par : Parity π) :
    ∃ k, (k = 0 ∨ ∃ l, k = l+1 ∧ Top (π l).2.1) ∧ ∀ i ≥ k, ¬Top (π i).2.1 := by
  obtain ⟨e,he,recurs,n,upper⟩ := par
  apply cut_aux _ n
  obtain ⟨i,_,hit⟩ := recurs 0
  have le : e ≤ G.lo + G.width := by
    rw [← hit]
    exact Nat.add_le_add_left (Nat.le_of_lt_succ (π i).2.1.2.isLt) _
  intro j hj top
  have h := upper j hj
  unfold target at h
  unfold Top at top
  omega

variable {init : Pos G → Fin m} {A : Table (restricted G) m} {T : Table G m}

/-- The full table takes a listed reply into the losing set, using
the lower table exactly on lower offers, reinitializing on the top. -/
private def Implements (t : Tree G) (b : Nat) (init : Pos G → Fin m)
    (A : Table (restricted G) m) (T : Table G m) :=
  ∀ x i a r j, losing t b x → enabled t x a → T x i a = some (r,j) →
    losing t b (nextPos t x a r) ∧ (Top a → j = init (nextPos t x a r)) ∧
      (¬Top a → A x i (down a) = some (r,j))

private theorem assemble (odd : (G.lo + G.width) % 2 = 1)
    (init : Pos G → Fin m) (A : Table (restricted G) m)
    (leg : 0 < G.width → Legal (tree t (losing t b)) A) :
    ∃ T : Table G m, Legal t T ∧ Implements t b init A T := by
  classical
  let U := losing t b
  let P := fun (x : Pos G) (a : Offer G) r =>
    listed t x a r ∧ (U x → U (nextPos t x a r))
  let T : Table G m := fun x i a =>
    if U x ∧ ¬Top a then A x i (down a)
    else if can : ∃ r, P x a r then
      some (can.choose,init (nextPos t x a can.choose))
    else none
  have lower (x : Pos G) (i : Fin m) (a : Offer G)
      (hx : U x) (low : ¬ Top a) (en : enabled t x a) :
      ∃ s j, listed t x a s ∧ U (nextPos t x a s) ∧ A x i (down a) = some (s,j) := by
    obtain ⟨r,hr,stay⟩ := staying odd hx a en
    have hen : enabled (tree t U) x (down a) := (enabled_iff ..).mpr en
    have hr' : listed (tree t U) x (down a) r := (listed_iff ..).mpr ⟨hr,stay⟩
    obtain ⟨s,j,hs,eq⟩ := leg (lower_width low) x i (down a) hen ⟨r,hr'⟩
    obtain ⟨listed,inside⟩ := (listed_iff ..).mp hs
    exact ⟨s,j,listed,inside,eq⟩
  refine ⟨T,?_,?_⟩
  · intro x i a en can
    by_cases use : U x ∧ ¬Top a
    · obtain ⟨s,j,hs,_,eq⟩ := lower x i a use.1 use.2 en
      exact ⟨s,j,hs,by simp only [T,ite_eq_left use,eq]⟩
    · have h : ∃ r, P x a r := by
        by_cases hx : U x
        · obtain ⟨r,hr,stay⟩ := staying odd hx a en
          exact ⟨r,hr,fun _ => stay⟩
        · obtain ⟨r,hr⟩ := can
          exact ⟨r,hr,fun p => False.elim (hx p)⟩
      exact ⟨h.choose,init (nextPos t x a h.choose),h.choose_spec.1,
        by unfold T; erw [ite_eq_right use,dite_eq_left h]⟩
  · intro x i a r j hx en eq
    by_cases top : Top a
    · obtain ⟨s,hs,stay⟩ := staying odd hx a en
      have h : ∃ r, P x a r := ⟨s,hs,fun _ => stay⟩
      unfold T at eq
      erw [ite_eq_right (show ¬(U x ∧ ¬Top a) from fun p => p.2 top),
        dite_eq_left h,Option.some.injEq,Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨h.choose_spec.2 hx,fun _ => rfl,fun low => False.elim (low top)⟩
    · unfold T at eq
      erw [ite_eq_left (show U x ∧ ¬Top a from ⟨hx,top⟩)] at eq
      obtain ⟨r',j',_,inside,e'⟩ := lower x i a hx top en
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans e'))
      exact ⟨inside,fun h => False.elim (top h),fun _ => eq⟩

private theorem Implements.stays (imp : Implements t b init A T)
    (hx : losing t b x₀) {w : History G} {x : Pos G} {i : Fin m}
    (p : follows t T x₀ (init x₀) w x i) : losing t b x := by
  induction p with
  | start => exact hx
  | extend _ en _ _ eq ih => exact (imp _ _ _ _ _ ih en eq).1

private theorem Implements.spoils (imp : Implements t b init A T)
    (odd : (G.lo + G.width) % 2 = 1)
    (bad : 0 < G.width → ∀ y, losing t b y →
      Spoils (tree t (losing t b)) A (init y) y h)
    (hx : losing t b x₀) : Spoils t T (init x₀) x₀ h := by
  constructor
  · intro w x i p _ a en
    obtain ⟨r,hr,_⟩ := staying odd (imp.stays hx p) a en
    exact ⟨r,hr⟩
  · intro π inf safe par
    obtain ⟨k,start,low⟩ := cut odd par
    obtain ⟨mem,mem₀,orig,edges⟩ := Run.infinite_iff.mp inf
    have inside (n : Nat) : losing t b (π n).1 := by
      have p := edges.follows_pref n
      rw [mem₀,orig] at p
      exact imp.stays hx p
    have fresh : mem k = init (π k).1 := by
      rcases start with rfl | ⟨l,rfl,top⟩
      · rw [mem₀,orig]
      · have e := edges l
        rw [← e.dest]
        exact (imp _ _ _ _ _ (inside l) e.enabled e.answer).2.1 top
    have lower := bad (lower_width (low k (Nat.le_refl k))) _ (inside k)
    let ρ := fun j => π (k+j)
    apply lower.2 (project ∘ ρ)
    · apply Run.infinite_iff.mpr
      refine ⟨fun j => mem (k+j),fresh,rfl,fun i => ?_⟩
      have e := edges (k+i)
      have lt := low (k+i) (by omega)
      have act := imp _ _ _ _ _ (inside (k+i)) e.enabled e.answer
      refine ⟨?_,?_,?_,act.2.2 lt⟩
      · simp only [Function.comp_apply,project,enabled_iff]
        exact e.enabled
      · simp only [Function.comp_apply,project,listed_iff]
        exact ⟨e.listed,act.1⟩
      · simp only [Function.comp_apply,project,next_eq]
        exact e.dest
    · intro n
      apply HitGame.Section.same_pairs (Run.safe_tail (π := π) safe k n)
      simp only [pref,List.map_map]
      apply List.map_congr_left
      intro i _
      exact (project_eq (low (k+i) (by omega))).symm
    · apply parity_of_targets (parity_tail par k)
      intro i
      exact (project_target (low (k+i) (by omega))).symm

/-- Transfer a single table spoiling every losing position of the
lower restriction. The initialization map and memory size are kept.
The two caps are arbitrary and unchanged. -/
theorem lift (odd : (G.lo + G.width) % 2 = 1)
    (init : Pos G → Fin m) (A : Table (restricted G) m)
    (lower : 0 < G.width →
      let u := tree t (losing t b)
      Legal u A ∧ ∀ x, ¬EveWins u x b → Spoils u A (init x) x h) :
    ∃ T : Table G m, Legal t T ∧
      ∀ x, ¬EveWins t x b → Spoils t T (init x) x h := by
  obtain ⟨T,leg,imp⟩ := assemble odd init A (fun pos => (lower pos).1)
  exact ⟨T,leg,fun _ => imp.spoils odd
    (fun pos y hy => (lower pos).2 y (restricted_loss pos odd hy))⟩

/-- At a singleton odd interval any initialization works. No lower
table is queried. -/
theorem singleton (t : Tree G) (zero : G.width = 0)
    (odd : (G.lo + G.width) % 2 = 1) (b h : Nat) (init : Pos G → Fin m) :
    ∃ T : Table G m, Legal t T ∧
      ∀ x, ¬EveWins t x b → Spoils t T (init x) x h :=
  lift odd init (fun _ _ _ => none) (fun pos => by omega)

/-- Greatest odd step at fixed caps and fixed memory. The inductive
hypothesis is used only for the one annotated game and tree. -/
theorem step (t : Tree G) (odd : (G.lo + G.width) % 2 = 1)
    (hm : 0 < m)
    (ih : ∀ D : Game, D.states = G.states → D.colors = G.colors → D.lo = G.lo →
      D.width + 1 = G.width → ∀ u : Tree D,
        ∃ (init : Pos D → Fin m) (A : Table D m), Legal u A ∧
          ∀ x, ¬EveWins u x b → Spoils u A (init x) x h) :
    ∃ (init : Pos G → Fin m) (T : Table G m), Legal t T ∧
      ∀ x, ¬EveWins t x b → Spoils t T (init x) x h := by
  by_cases zero : G.width = 0
  · exact ⟨_,singleton t zero odd b h (fun _ => ⟨0,hm⟩)⟩
  have width : (restricted G).width + 1 = G.width := by
    change G.width - 1 + 1 = G.width
    omega
  obtain ⟨init,A,good⟩ := ih (restricted G) rfl rfl rfl width (tree t (losing t b))
  exact ⟨init,lift odd init A (fun _ => good)⟩

open Optimized

/-- Deleting an odd maximum leaves the optimized parameters unchanged. -/
theorem targetSize_eq {D : Game} (odd : (G.lo + G.width) % 2 = 1)
    (lo : D.lo = G.lo) (width : D.width + 1 = G.width) :
    targetSize G = targetSize D := by
  unfold targetSize evens
  rw [lo,List.range_succ,List.filter_append,← width]
  rw [← width] at odd
  simp [odd]

/-- The odd case of the optimized induction, including a singleton
and allowing a game with no states. -/
theorem optimized (odd : (G.lo + G.width) % 2 = 1)
    (ih : ∀ D : Game, D.states = G.states → D.colors = G.colors → D.lo = G.lo →
      D.width + 1 = G.width →
      WithInit D (labels D.states D.colors (targetSize D)) (bound D).corr) :
    WithInit G (labels G.states G.colors (targetSize G)) (bound G).corr := by
  intro t h
  by_cases zero : G.width = 0
  · have size : targetSize G = 0 := by
      rw [zero,Nat.add_zero] at odd
      simp [targetSize,evens,zero,List.range_succ,odd]
    have hm : 0 < labels G.states G.colors (targetSize G) := by
      rw [size,labels]
      exact Nat.zero_lt_one
    exact ⟨_,singleton t zero odd _ _ (fun _ => ⟨0,hm⟩)⟩
  · let D := restricted G
    have width : D.width + 1 = G.width := by
      change G.width - 1 + 1 = G.width
      omega
    have size : targetSize G = targetSize D := targetSize_eq odd rfl width
    have lower := ih D rfl rfl rfl width
    unfold bound at lower ⊢
    rw [size]
    obtain ⟨init,A,good⟩ := lower (tree t (losing t ((bound D).corr h))) h
    exact ⟨init,lift odd init A (fun _ => good)⟩

end Index.Factor.Odd
