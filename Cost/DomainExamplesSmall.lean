import Cost.DomainCount
import Cost.DomainAccumDecision
import Cost.DomainUpper
import Cost.DomainPipes

/-! The first three examples of Appendix B. Direct recognition and
cardinality proofs avoid evaluating the general decision procedure. -/
namespace Index.Domain.ExamplesSmall
open Factor

private theorem constant_even : MaxEven (fun _ => 0) :=
  ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩

/- The constant zero tree. -/

def singleton : Aut 2 where
  states := 1
  initial _ := true
  priority _ := 0
  delta a _ _ _ := decide (a = 0)

def allZero : InputTree 2 := fun _ => 0

theorem singleton_iff (t : InputTree 2) : singleton.accepts t ↔ t = allZero := by
  constructor
  · rintro ⟨ρ,⟨_,step⟩,_⟩
    exact funext fun u => of_decide_eq_true (step u)
  · rintro rfl
    exact ⟨fun _ => (0 : Fin 1),⟨rfl,fun _ => rfl⟩,fun _ => constant_even⟩

theorem singleton_size : (∃ t, singleton.accepts t) ∧ FiniteLanguage singleton :=
  ⟨⟨allZero,(singleton_iff _).mpr rfl⟩,
    [allZero],fun t h => List.mem_singleton.mpr ((singleton_iff t).mp h)⟩

/- At most one occurrence of 1 in the whole tree. Each state is the
remaining allowance in that subtree, distributed to both children. -/

def sparse : Aut 2 where
  states := 2
  initial _ := true
  priority _ := 0
  delta a q x y := decide (a.val + x.val + y.val ≤ q.val)

def AtMostOne (t : InputTree 2) :=
  ∀ u v, t u = 1 → t v = 1 → u = v

private theorem root_cost {t : InputTree 2} {ρ : Addr → Fin 2}
    (step : ∀ u, (t u).val + (ρ (u++[false])).val + (ρ (u++[true])).val ≤ (ρ u).val)
    (u v : Addr) (hit : t (u++v) = 1) : (ρ u).val = 1 := by
  induction v generalizing u with
  | nil =>
    rw [List.append_nil] at hit
    have := step u
    omega
  | cons d v ih =>
    have e := ih (u++[d]) (by simpa using hit)
    have := step u
    cases d <;> omega

private theorem sparse_sound {t : InputTree 2} (h : sparse.accepts t) : AtMostOne t := by
  obtain ⟨ρ,⟨_,leg⟩,_⟩ := h
  change Addr → Fin 2 at ρ
  have step (u) : (t u).val + (ρ (u++[false])).val + (ρ (u++[true])).val ≤ (ρ u).val :=
    of_decide_eq_true (leg u)
  have both (u v w : Addr) (a : t (u++v) = 1) (b : t (u++w) = 1) : v = w := by
    induction v generalizing u w with
    | nil =>
      rw [List.append_nil] at a
      cases w with
      | nil => rfl
      | cons d w =>
        have e := root_cost step (u++[d]) w (by simpa using b)
        have := step u
        cases d <;> omega
    | cons d v ih =>
      have e := root_cost step (u++[d]) v (by simpa using a)
      have := step u
      cases w with
      | nil =>
        rw [List.append_nil] at b
        cases d <;> omega
      | cons c w =>
        have k := root_cost step (u++[c]) w (by simpa using b)
        have eq : d = c := by cases d <;> cases c <;> first | rfl | omega
        subst c
        exact congrArg (List.cons d) (ih (u++[d]) w (by simpa using a) (by simpa using b))
  exact fun v w => both [] v w

private theorem sparse_complete {t : InputTree 2} (h : AtMostOne t) : sparse.accepts t := by
  classical
  let hit (u : Addr) := ∃ v, t (u++v) = 1
  let ρ (u : Addr) : Fin 2 := if hit u then 1 else 0
  refine ⟨ρ,⟨rfl,fun u => ?_⟩,fun _ => constant_even⟩
  apply decide_eq_true
  have head : t u = 1 → hit u := fun a => ⟨[],by simpa using a⟩
  have child (d) (m : hit (u++[d])) : hit u ∧ t u = 0 := by
    obtain ⟨v,a⟩ := m
    refine ⟨⟨d::v,by simpa using a⟩,?_⟩
    by_cases b : t u = 1
    · have eq := congrArg List.length (h _ _ b a)
      simp at eq
    · omega
  have excl : hit (u++[false]) → ¬ hit (u++[true]) := by
    rintro ⟨v,a⟩ ⟨w,b⟩
    have := h _ _ a b
    simp at this
  change (t u).val + (ρ (u++[false])).val + (ρ (u++[true])).val ≤ (ρ u).val
  by_cases left : hit (u++[false])
  · simp [ρ,left,excl left,(child false left).1,(child false left).2]
  by_cases right : hit (u++[true])
  · simp [ρ,left,right,(child true right).1,(child true right).2]
  by_cases full : hit u
  · simp [ρ,left,right,full]; omega
  · have ne := mt head full
    simp [ρ,left,right,full]; omega

theorem sparse_iff (t : InputTree 2) : sparse.accepts t ↔ AtMostOne t :=
  ⟨sparse_sound,sparse_complete⟩

theorem sparse_countable : CountableLanguage sparse := by
  apply Count.Cut.countable singleton sparse singleton_size.2
  intro t h
  apply Count.Cut.closure_of_ray
  intro d
  by_cases existsOne : ∃ u, t u = 1
  · obtain ⟨u,a⟩ := existsOne
    refine ⟨u.length+1,(singleton_iff _).mpr ?_⟩
    funext v
    change t (Odd.pref d (u.length+1) ++ v) = 0
    by_cases b : t (Odd.pref d (u.length+1) ++ v) = 1
    · have := congrArg List.length (sparse_sound h _ _ a b)
      simp [Odd.pref] at this
      omega
    · omega
  · refine ⟨0,(singleton_iff _).mpr ?_⟩
    funext v
    have ne : t v ≠ 1 := fun e => existsOne ⟨_,e⟩
    change t v = 0
    omega

private def spot (n : Nat) : InputTree 2 :=
  fun u => if u = List.replicate n false then 1 else 0

private theorem spot_ok (n : Nat) : sparse.accepts (spot n) := by
  apply sparse_complete
  intro u v a b
  simp [spot] at a b
  exact a.trans b.symm

private theorem spot_inj {i j : Nat} (e : spot i = spot j) : i = j := by
  have h := congrFun e (List.replicate i false)
  simp [spot] at h
  exact h

theorem sparse_infinite : ¬FiniteLanguage sparse := by
  classical
  rintro ⟨xs,cover⟩
  let f (i : Fin (xs.length+1)) : Fin xs.length :=
    ⟨xs.idxOf (spot i),List.idxOf_lt_length_of_mem (cover _ (spot_ok _))⟩
  have read (i) : xs.get (f i) = spot i :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (cover _ (spot_ok i)))
  obtain ⟨i,j,lt,same⟩ := Sharp.finite_collision f
  have := spot_inj ((read i).symm.trans ((congrArg xs.get same).trans (read j)))
  omega

/- A free leftmost ray. State 0 checks the all-zero tree and state 1
passes the freedom only to the left child. -/

def ray : Aut 2 where
  states := 2
  initial q := decide (q = 1)
  priority _ := 0
  delta a q x y := decide (x = q ∧ y = 0 ∧ a ≤ q)

def OnlyLeft (t : InputTree 2) := ∀ u, true ∈ u → t u = 0

private theorem forced {t : InputTree 2} {ρ : Addr → Fin 2}
    (leg : ∀ u, ray.delta (t u) (ρ u) (ρ (u++[false])) (ρ (u++[true])))
    (u : Addr) (off : ρ [] = 0 ∨ true ∈ u) : t u = 0 := by
  have rule (v) : ρ (v++[false]) = ρ v ∧ ρ (v++[true]) = 0 ∧ t v ≤ ρ v :=
    of_decide_eq_true (leg v)
  have zero : ρ u = 0 := by
    induction u using Labeling.snocInd with
    | nil => simpa using off
    | snoc u d ih =>
      cases d
      · rw [(rule u).1]
        exact ih (by simpa using off)
      · exact (rule u).2.1
  have := (rule u).2.2
  omega

theorem ray_iff (t : InputTree 2) : ray.accepts t ↔ OnlyLeft t := by
  constructor
  · rintro ⟨ρ,⟨_,leg⟩,_⟩ u off
    exact forced (ρ := ρ) leg u (.inr off)
  · intro limited
    let ρ (u : Addr) : Fin 2 := if true ∈ u then 0 else 1
    refine ⟨ρ,⟨rfl,fun u => ?_⟩,fun _ => constant_even⟩
    change decide (ρ (u++[false]) = ρ u ∧ ρ (u++[true]) = 0 ∧ t u ≤ ρ u) = true
    by_cases h : true ∈ u
    · simp [ρ,h,limited u h]
    · simp [ρ,h]; omega

theorem ray_uncountable : ¬ CountableLanguage ray := by
  rintro ⟨e,cover⟩
  let bit (n : Nat) : Fin 2 :=
    match e n with
    | none => 0
    | some t => if t (List.replicate n false) = 0 then 1 else 0
  let t (u : Addr) : Fin 2 := if true ∈ u then 0 else bit u.length
  have ok : ray.accepts t := (ray_iff _).mpr (fun u h => by simp [t,h])
  obtain ⟨n,eq⟩ := cover t ok
  have read : t (List.replicate n false) = bit n := by simp [t]
  have flip : bit n = if t (List.replicate n false) = 0 then 1 else 0 := by
    unfold bit; rw [eq]
  rw [read] at flip
  split at flip <;> omega

private theorem test_varies {P : Aut 2} {q : P.Q} (h : (tests P).schema.V q) : varies P q :=
  (Bool.and_eq_true_iff.mp h).2

private theorem zero_state_fixed : ¬ (tests ray).schema.V (0 : Fin 2) := by
  intro varied
  have v := test_varies (P := ray) (q := (0 : Fin 2)) varied
  obtain ⟨t,s,⟨ρ,h⟩,⟨σ,k⟩,ne⟩ := (varies_iff ..).mp v
  apply ne
  funext u
  exact (forced (ρ := ρ) h.1.2 u (.inl (root_state ray h))).trans
    (forced (ρ := σ) k.1.2 u (.inl (root_state ray k))).symm

theorem ray_noMixed : (tests ray).noMixed := by
  apply (tests ray).noMixed_iff.mpr
  intro q x y step
  change Fin 2 at q x y
  obtain ⟨a,ok⟩ := Lower.retained_step (P := ray) step
  have leg := (trim_step ray ok).2.2.2
  have right : y = (0 : Fin 2) := (of_decide_eq_true leg).2.1
  have fixed : ¬(tests ray).schema.V y := right.symm ▸ zero_state_fixed
  constructor
  · exact fun _ variableY _ => fixed variableY
  · rintro ⟨p,i,j,_,lt,_,h,_,_,_,walk⟩
    have vy := (walk i (Nat.le_refl _) lt).1.2.1
    rw [h] at vy
    exact (fixed vy).elim

/-- Adjacent rows of the domain classification separated by the
three concrete languages. -/
theorem examples :
    (Every singleton 0 0 ∧ ¬ Every singleton 1 0) ∧
    (Every sparse 0 1 ∧ ¬ Every sparse 0 0) ∧
    (Every ray 1 1 ∧ ¬ Every ray 0 1) := by
  refine ⟨⟨finite_every singleton rfl singleton_size.2,?_⟩,
    ⟨(cobuchi_criterion sparse).mpr sparse_countable,
      fun h => sparse_infinite ((even_criterion sparse (lo := 0) rfl).mp h)⟩,
    ⟨noMixed_every ray ray_noMixed,fun h => ray_uncountable ((cobuchi_criterion ray).mp h)⟩⟩
  intro h
  have no := (odd_criterion singleton (lo := 1) rfl).mp h
  exact Bool.eq_false_iff.mp no ((Cost.Prefix.inhabitedTree_iff ..).mpr singleton_size.1)

end Index.Domain.ExamplesSmall
