import Std

namespace Index.Payment

theorem leastIndex {P : Nat → Prop} (n : Nat) (hn : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j < i → ¬ P j := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hjp⟩ := h
      obtain ⟨i, hi, hip, hmin⟩ := ih j hj hjp
      exact ⟨i, by omega, hip, hmin⟩
    · exact ⟨n, Nat.le_refl _, hn, fun j hj hp => h ⟨j, hj, hp⟩⟩

abbrev Top (R : Type) := R ⊕ Unit

def Top.lt (lt : R → R → Prop) : Top R → Top R → Prop :=
  Sum.Lex lt (fun _ _ => False)

theorem Top.wf {lt : R → R → Prop} (wf : WellFounded lt) :
    WellFounded (Top.lt lt) :=
  Sum.lex_wf wf ⟨fun a => .intro a fun _ h => False.elim h⟩

def Tuple (R : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => Top R × Tuple R n

@[instance_reducible] def Tuple.order {R : Type} {r : R → R → Prop} (wf : WellFounded r) :
    (n : Nat) → WellFoundedRelation (Tuple R n)
  | 0 => ⟨fun _ _ => False, ⟨fun a => .intro a fun _ h => False.elim h⟩⟩
  | n + 1 => Prod.lex ⟨Top.lt r, Top.wf wf⟩ (Tuple.order wf n)

def padded {R : Type} (n : Nat) (xs : Nat → Option R) : Tuple R n :=
  match n with
  | 0 => ()
  | n + 1 => (xs 0 |>.elim (.inr ()) Sum.inl, padded n (fun i => xs (i + 1)))

theorem padded_lt {R : Type} {r : R → R → Prop} (wf : WellFounded r)
    {n i : Nat} {xs ys : Nat → Option R} (hi : i < n)
    (eq : ∀ j, j < i → xs j = ys j)
    (lt : Top.lt r ((xs i).elim (.inr ()) Sum.inl) ((ys i).elim (.inr ()) Sum.inl)) :
    (Tuple.order wf n).rel (padded n xs) (padded n ys) := by
  induction n generalizing i xs ys with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact Prod.Lex.left _ _ lt
    | succ i =>
      simp only [padded]
      simp only [eq 0 (Nat.zero_lt_succ i)]
      apply Prod.Lex.right
      exact ih (by omega) (fun j hj => eq (j + 1) (by omega)) lt

theorem sum_charge_bound {A : Type} (f : A → Nat) (xs : List A) (K : Nat)
    (h : ∀ x ∈ xs, f x ≤ K) : (xs.map f).sum ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sum_charge_add {A : Type} (f g : A → Nat) (xs : List A) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_charge_positive {A : Type} {f : A → Nat} {xs : List A}
    (h : ∃ x ∈ xs, 0 < f x) : 0 < (xs.map f).sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    obtain ⟨x, hx, hp⟩ := h
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with rfl | hx
    · omega
    · have := ih ⟨x, hx, hp⟩
      omega


/-- Keep the unmarked extensions until the first rank decrease. If all
ranks agree, append the marked extension. The first changed position
witnesses lexicographic descent, with a missing position treated as top. -/
theorem select_prefix {A R : Type} {lt : R → R → Prop}
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (ρ : A → R) (xs : List A) (f : A → A) (z : A)
    (sorted : xs.Pairwise (fun a b => lt (ρ b) (ρ a)))
    (down : ∀ x ∈ xs, ρ (f x) = ρ x ∨ lt (ρ (f x)) (ρ x))
    (last : ∀ x ∈ xs, lt (ρ z) (ρ x)) :
    ∃ ys : List A, ys ≠ [] ∧
      ys.Pairwise (fun a b => lt (ρ b) (ρ a)) ∧
      (∀ j, j ≤ ys.length → j ≤ xs.length →
        ys.take j = (xs.map f).take j) ∧
      (∀ y ∈ ys, y ∈ xs.map f ∨ y = z) ∧
      ∃ i < ys.length,
        (∀ j, j < i → (ys.map ρ)[j]? = (xs.map ρ)[j]?) ∧
        Top.lt lt (((ys.map ρ)[i]?).elim (.inr ()) Sum.inl)
          (((xs.map ρ)[i]?).elim (.inr ()) Sum.inl) := by
  classical
  by_cases h : ∃ i, ∃ hi : i < xs.length, ρ (f xs[i]) ≠ ρ xs[i]
  · obtain ⟨k, hk, hdiff⟩ := h
    obtain ⟨i, hik, ⟨hi, hdiff⟩, hfirst⟩ :=
      leastIndex (P := fun i => ∃ hi : i < xs.length, ρ (f xs[i]) ≠ ρ xs[i])
        k ⟨hk, hdiff⟩
    have same : ∀ j, ∀ hj : j < i, ρ (f (getElem xs j (by omega))) = ρ (getElem xs j (by omega)) :=
      fun j hj => Classical.byContradiction fun h => hfirst j hj ⟨by omega, h⟩
    let ys := (xs.map f).take (i + 1)
    have hlen : ys.length = i + 1 := by
      simp [ys, List.length_take, Nat.min_eq_left (show i + 1 ≤ xs.length by omega)]
    have get (j) (hj : j < ys.length) :
        ys[j] = f (getElem xs j (by omega)) := by simp [ys]
    refine ⟨ys, by intro e; simp [e] at hlen, ?_, ?_, ?_, i, by omega, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro u v hu hv huv
      rw [get u hu, get v hv, same u (by omega)]
      have hs := (List.pairwise_iff_getElem.mp sorted) u v (by omega) (by omega) huv
      rcases down (getElem xs v (by omega)) (List.getElem_mem _) with he | hd
      · rwa [he]
      · exact trans hd hs
    · intro j hj _
      simp [ys, List.take_take, Nat.min_eq_left (show j ≤ i + 1 by omega)]
    · intro y hy
      exact Or.inl (List.mem_of_mem_take hy)
    · intro j hj
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega)]
      simp [get, same j hj]
    · rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem hi]
      simp only [Option.map_some, Option.elim_some, get]
      exact Sum.Lex.inl ((down xs[i] (List.getElem_mem hi)).resolve_left hdiff)
  · have same : ∀ i, ∀ hi : i < xs.length, ρ (f xs[i]) = ρ xs[i] :=
      fun i hi => Classical.byContradiction fun hne => h ⟨i, hi, hne⟩
    have hm : (xs.map f).map ρ = xs.map ρ := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        simpa using same i (by simpa using hi)
    let ys := xs.map f ++ [z]
    have hlen : ys.length = xs.length + 1 := by simp [ys]
    refine ⟨ys, by simp [ys], ?_, ?_, ?_, xs.length, by omega, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · have ht := (List.pairwise_map (f := ρ) (R := fun a b => lt b a)).mpr sorted
        exact (List.pairwise_map (f := ρ)).mp (hm.symm ▸ ht)
      · intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hzb : b = z := by simpa using hb
        rw [hzb, same i hi]
        exact last _ hx
    · intro j _ hj
      exact List.take_append_of_le_length (by simpa using hj)
    · intro y hy
      simpa [ys] using hy
    · intro j hj
      simp [ys, List.map_append, hm, List.getElem?_append, hj]
    · simp [ys, List.map_append, hm]
      exact Sum.Lex.sep _ _

end Index.Payment
