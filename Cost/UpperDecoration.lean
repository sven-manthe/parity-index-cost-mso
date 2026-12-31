import Cost.UpperPlan

namespace Cost.Upper
open Row Index.Round
variable {α : Type} {T : Tree α} {m : Nat}

theorem live_parent {r : Addr} {e : Mark} (h : Live T (r ++ [e])) : Live T r := by
  generalize heq : r ++ [e] = u at h
  cases h with
  | root => simp at heq
  | @next s f hs _ _ =>
    have eq := List.append_inj heq (by
      have := congrArg List.length heq
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega)
    rw [eq.1]
    exact hs

noncomputable def leastPlan (available : ∀ r, Live T r → Nonempty (Plan T m r))
    (r : Addr) (live : Live T r) : Plan T m r :=
  let minimum := least_nat (p := fun p => ∃ P : Plan T m r, P.column = p)
    (by obtain ⟨P⟩ := available r live; exact ⟨P.column,P,rfl⟩)
  minimum.choose_spec.1.choose

theorem leastPlan_minimal (available : ∀ r, Live T r → Nonempty (Plan T m r))
    (r : Addr) (live : Live T r) (P : Plan T m r) :
    (leastPlan available r live).column ≤ P.column := by
  let minimum := least_nat (p := fun p => ∃ P : Plan T m r, P.column = p)
    (by obtain ⟨Q⟩ := available r live; exact ⟨Q.column,Q,rfl⟩)
  change minimum.choose_spec.1.choose.column ≤ P.column
  rw [minimum.choose_spec.1.choose_spec]
  exact minimum.choose_spec.2 _ ⟨P,rfl⟩

/-- Assign commitments by address, inheriting a suffix exactly at the
selected main successor and choosing a fresh least plan elsewhere. -/
noncomputable def assign (available : ∀ r, Live T r → Nonempty (Plan T m r))
    (r : Addr) (hr : Live T r) : Plan T m r := by
  classical
  by_cases hn : r = []
  · exact leastPlan available r hr
  · have eq := List.dropLast_concat_getLast hn
    have parentLive : Live T r.dropLast := live_parent (eq.symm ▸ hr)
    let P := assign available r.dropLast parentLive
    exact if h : P.choice = .test P.column (r.getLast hn) then
      eq ▸ P.tail h
    else leastPlan available r hr
termination_by r.length
decreasing_by simp only [List.length_dropLast]; cases r <;> simp_all <;> omega

theorem assign_root (available : ∀ r, Live T r → Nonempty (Plan T m r)) :
    assign available [] .root = leastPlan available [] .root := by
  rw [assign]
  simp

theorem assign_append (available : ∀ r, Live T r → Nonempty (Plan T m r))
    {r : Addr} {e : Mark} (hr : Live T r) (he : Live T (r ++ [e])) :
    let P := assign available r hr
    assign available (r ++ [e]) he =
      if h : P.choice = .test P.column e then P.tail h
        else leastPlan available (r ++ [e]) he := by
  classical
  dsimp only
  rw [assign.eq_1 available (r ++ [e]) he]
  have nonempty : r ++ [e] ≠ [] := by simp
  simp only [dite_eq_right nonempty]
  have helper (q : Addr) (f : Mark) (eq : q ++ [f] = r ++ [e]) :
      (let P := assign available q (live_parent (eq.symm ▸ he))
       if h : P.choice = .test P.column f then
         eq ▸ P.tail h
       else leastPlan available (r ++ [e]) he) =
      (let P := assign available r hr
       if h : P.choice = .test P.column e then P.tail h
       else leastPlan available (r ++ [e]) he) := by
    obtain ⟨same,edge⟩ := List.append_inj eq (by
      have := congrArg List.length eq
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      omega)
    simp at edge
    subst q
    subst f
    rfl
  exact helper _ _ (List.dropLast_concat_getLast nonempty)


noncomputable def decoration (available : ∀ r, Live T r → Nonempty (Plan T m r)) :
    Deco := fun r => by
  classical
  exact if h : Live T r then (assign available r h).choice else .length

@[simp] theorem decoration_at (available : ∀ r, Live T r → Nonempty (Plan T m r))
    {r} (hr : Live T r) : decoration available r = (assign available r hr).choice := by
  unfold decoration
  split
  · rfl
  · contradiction

theorem decoration_legal (available : ∀ r, Live T r → Nonempty (Plan T m r)) :
    Legal T (decoration available) := by
  intro r hr p e h
  rw [decoration_at available hr] at h
  obtain ⟨_,_,_,hv,_,d,hd,hpd⟩ := (assign available r hr).test_data h
  have := effective_bound hd
  exact ⟨by omega,hv,d,hd,hpd⟩

theorem alternate_plan {r : Nat → Addr} {e : Nat → Mark} {d : Nat} (hd : 2 ≤ d)
    (hm : d ≤ m) (live : ∀ i, Live T (r i)) (valid : ∀ i, Valid T (r i) (e i))
    (cont : ∀ i, ¬ T.stop (r i) (e i)) (walk : ∀ i, r (i+1) = r i ++ [e i])
    (ge : ∀ i, ∃ l, Effective T (r i) (e i) l ∧ d ≤ l)
    (yes : Often (fun i => (e i).yes = true ∧ Effective T (r i) (e i) d)) (n : Nat) :
    ∃ P : Plan T m (r n), P.column+2 = d := by
  refine ⟨{ column := d-2, col_bound := by omega, row := fun i => r (n+i),
            edge := fun i => e (n+i), finish := none, start := by simp,
            live := live n, steps := ?_, outcome := ?_ },by dsimp; omega⟩
  · intro i _
    obtain ⟨l,hl,hge⟩ := ge (n+i)
    exact ⟨walk (n+i),valid _,cont _,l,hl,by omega⟩
  · refine .inr ⟨rfl,?_⟩
    intro j
    obtain ⟨i,hi,hy,he⟩ := yes (n+j)
    refine ⟨i-n,by omega,.inl ⟨?_,?_⟩⟩
    · simpa [show n+(i-n) = i by omega] using hy
    · simpa [show n+(i-n) = i by omega,show d-2+2 = d by omega] using he

end Cost.Upper
