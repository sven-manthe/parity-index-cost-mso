import Index.Descent

/-! Local rules of the stable closed group and of the main path after
entry. These implications are independent of any rank or parity game. -/
namespace Index.Round

variable {d u v h K c i j : Nat} {raw : Nat → Nat} {f : Nat → Action}
  {hit old restart : Nat → Prop}

theorem Routes.trans {a b c : Nat} (ab : Routes K u d a b) (bc : Routes K u d b c) :
    Routes K u d a c :=
  fun _ hg ha => bc _ hg (ab _ hg ha)

theorem Routes.refl {a : Nat} : Routes K u d a a := fun _ _ hle => hle

theorem blank_candidate (s : StreamSafe d h f hit) (hi : ¬hit i) :
    candidate K f raw i = raw i := by
  obtain ⟨hn,hb⟩ := s.blank i hi
  simp [candidate,hn,hb,update]

/-- On a blank tail outer ceilings stabilize, even if they start at
infinity. If any finite bound exists, minimize over all later bounds. -/
theorem blank_stable (s : StreamSafe d h f hit) (quiet : ¬Often hit)
    (weak : ∀ i, innerAt K v d f raw i) :
    Eventually (fun i => Routes K v d (raw (i+1)) (candidate K f raw i)) := by
  obtain ⟨n,hn⟩ := not_often quiet
  have mono (i : Nat) (hi : n ≤ i) : Routes K v d (raw i) (raw (i+1)) := by
    have := weak i
    unfold innerAt at this
    rwa [blank_candidate s (hn i hi)] at this
  let bound (b : Nat) := Grid K v d b ∧ ∃ i ≥ n, raw i ≤ b
  by_cases ex : ∃ b, bound b
  · obtain ⟨b,⟨hg,j,hj,hb⟩,minimal⟩ := least_nat ex
    have limit (i : Nat) (hi : j ≤ i) : raw i ≤ b := by
      induction hi with
      | refl => exact hb
      | @step i hi ih => exact mono i (Nat.le_trans hj hi) _ hg ih
    refine ⟨j,fun i hi a ha hle => ?_⟩
    rw [blank_candidate s (hn i (by omega))]
    exact Nat.le_trans (limit i hi) (minimal a ⟨ha,i+1,by omega,hle⟩)
  · exact ⟨n,fun i hi a ha hle => False.elim (ex ⟨a,ha,i+1,by omega,hle⟩)⟩

/-- After entry into the main copy even a restart respects the inner
comparison. Every restart strictly decreases the outer ceiling. -/
theorem main_stable (s : StreamSafe d h f hit)
    (hv : u+h+(u+h) < K)
    (finite : Often hit → ∀ i, ∃ B, Ceiling K (u+h) d (raw i) B)
    (inner : ∀ i, innerAt K u d f raw i)
    (strict : ∀ i, restart i → ¬ Routes K (u+h) d (raw (i+1)) (candidate K f raw i)) :
    Eventually (fun t => ¬restart t) := by
  by_cases hits : Often hit
  · apply finite_marks s hits hv (finite hits)
    intro a b _ ex
    obtain ⟨i,hi,lt,hr⟩ := ex
    exact ⟨i,i,hi,Nat.le_refl _,lt,fun t _ _ => inner t,strict i hr,fun t _ _ => inner t⟩
  · obtain ⟨n,hn⟩ := blank_stable (v := u+h) s hits
      (fun i => Routes.relax (inner i) (by omega))
    exact ⟨n,fun i hi hr => strict i hr (hn i hi)⟩

def oldIn (hit old : Nat → Prop) (i : Nat) := old i ∧ ¬hit i
def diversion (hit old : Nat → Prop) (i : Nat) := ¬oldIn hit old i ∧ old (i+1)
def contact (hit old : Nat → Prop) (i : Nat) := oldIn hit old i ∨ old (i+1)

/-- At the start of the argument the distinguished pair has stabilized.
The same tuple c is used at every distinguished representative. -/
structure ClosedRules (K u d h c : Nat) (f : Nat → Action) (raw : Nat → Nat)
    (hit old : Nat → Prop) : Prop where
  group : ∀ i, old i → raw i = c
  weak : ∀ i, innerAt K (u+h) d f raw i
  strict : ∀ i, diversion hit old i →
    ¬ Routes K (u+h) d (raw (i+1)) (candidate K f raw i)
  outside : ∀ i, ¬contact hit old i → innerAt K u d f raw i

theorem ClosedRules.gap (r : ClosedRules K u d h c f raw hit old)
    (s : StreamSafe d h f hit) : Gap K u d h f raw hit (diversion hit old) := by
  intro a b ha ex
  obtain ⟨i,⟨hi,lt,div⟩,first⟩ := least_nat ex
  obtain ⟨j,⟨hij,hjb,last⟩,latest⟩ := greatest_nat
    (p := fun j => i ≤ j ∧ j < b ∧ contact hit old j) (b := b)
    ⟨i,Nat.le_refl _,lt,Or.inr div.2⟩ (fun _ hj => Nat.le_of_lt hj.2.1)
  refine ⟨i,j,hi,hij,hjb,?_,?_,?_⟩
  · have noOld (t : Nat) (ht : a ≤ t) (hti : t ≤ i) : ¬oldIn hit old t := by
      induction ht with
      | refl => exact fun hh => hh.2 ha
      | @step t ht ih =>
        intro hh
        have := first t ⟨ht,by omega,ih (by omega),hh.1⟩
        omega
    intro t ht ht'
    apply r.outside
    rintro (ho|ho)
    · exact noOld _ ht (by omega) ho
    · have := first t ⟨ht,by omega,noOld t ht (by omega),ho⟩
      omega
  · have toLast : Routes K (u+h) d (raw (i+1)) (raw (j+1)) := by
      rw [r.group _ div.2]
      rcases last with ⟨ho,hblank⟩|ho
      · have w := r.weak j
        unfold innerAt at w
        rwa [blank_candidate s hblank,r.group j ho] at w
      · rw [r.group _ ho]
        exact .refl
    exact fun back => r.strict i div (toLast.trans back)
  · intro t ht htb
    apply r.outside
    intro hc
    have := latest t ⟨by omega,htb,hc⟩
    omega

/-- The selected path either eventually stays outside or eventually takes
only exact blank extensions in the stable group. Exactness here concerns
the raw value. In the application time is constant on the group and the
state is preserved by every routing. -/
theorem ClosedRules.dichotomy (r : ClosedRules K u d h c f raw hit old)
    (s : StreamSafe d h f hit) (hv : u+h+(u+h) < K)
    (finite : Often hit → ∀ i, ∃ B, Ceiling K (u+h) d (raw i) B) :
    Eventually (fun i => ¬old i) ∨
    Eventually (fun i => old i ∧ ¬hit i ∧ raw (i+1) = candidate K f raw i) := by
  have done : Eventually (fun i => ¬ diversion hit old i) := by
    by_cases hits : Often hit
    · exact finite_marks s hits hv (finite hits) (r.gap s)
    · obtain ⟨n,hn⟩ := blank_stable s hits r.weak
      exact ⟨n,fun i hi div => r.strict i div (hn i hi)⟩
  obtain ⟨n,hn⟩ := done
  by_cases out : ∃ t ≥ n, ¬old t
  · obtain ⟨t,ht,ho⟩ := out
    left
    refine ⟨t,fun i hi => ?_⟩
    induction hi with
    | refl => exact ho
    | @step i hi ih =>
      exact fun ho' => hn i (Nat.le_trans ht hi) ⟨fun h => ih h.1,ho'⟩
  · have allOld (i : Nat) (hi : n ≤ i) : old i :=
      Classical.byContradiction (fun h => out ⟨i,hi,h⟩)
    right
    refine ⟨n,fun i hi => ?_⟩
    have next := allOld (i+1) (by omega)
    have quiet : ¬hit i := fun hit' => hn i hi ⟨fun h => h.2 hit',next⟩
    exact ⟨allOld i hi,quiet,by rw [blank_candidate s quiet,r.group i (allOld i hi),
      r.group _ next]⟩

end Index.Round
