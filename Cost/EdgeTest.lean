import Cost.Paint

/-! Testing a single edge at an arbitrary selected source. The chosen
side subtree is checked in its entirety, with exactly the recorded
score mask. In particular every requested score uses the same run. -/
namespace Cost.Prefix.Edge
open Index Index.Factor
open Profile
variable {l m r : Nat} (A : Aut m) (view : Fin m → Fin l)
  (hit : Fin r → Fin m → Prop) [∀ i, DecidablePred (hit i)]
  (d : Bool) (a b : A.Q) (μ : Mask r)

abbrev Guess := Fin m × A.Q × Bool
abbrev Data := (Fin m × Bool) × Guess A

def Valid (t : Addr → Fin m × Bool) (x : Addr → Guess A) :=
  Reg.Subtree (!d) (fun u => (t u).2) (fun u => (x u).2.2) ∧
  (∀ u, (t u).2 = true ∨ (x u).2.2 = true → view (x u).1 = view (t u).1) ∧
  (∀ u, (t u).2 = true → A.delta (x u).1 a
      (if d then (x (u++[false])).2.1 else b) (if d then b else (x (u++[true])).2.1) = true) ∧
  (∀ u, (x u).2.2 = true → A.delta (x u).1 (x u).2.1
      (x (u++[false])).2.1 (x (u++[true])).2.1 = true) ∧
  (∀ η : Word.Ray, MaxEven (fun i =>
    if (x (Odd.pref η i)).2.2 then A.priority (x (Odd.pref η i)).2.1 else 0)) ∧
  ∀ j, μ j = true ↔ ∃ u, ((t u).2 = true ∨ (x u).2.2 = true) ∧ hit j (x u).1

def score (j : Fin r) : Reg (fun z : Addr → Data A =>
    μ j = true ↔ ∃ u, ((z u).1.2 = true ∨ (z u).2.2.2 = true) ∧ hit j (z u).2.1) :=
  (Reg.top (fun _ : Data A => μ j = true)).equiv
    (Reg.somewhere (fun x : Data A => (x.1.2 = true ∨ x.2.2.2 = true) ∧ hit j x.2.1))

def check : Reg (fun t => ∃ x, Valid A view hit d a b μ t x) :=
  Reg.ex (Listing.prod (.fin m) (.prod (.fin A.states) .bool))
    (Reg.and (Reg.subtree (!d) (fun x : Data A => x.1.2) (fun x => x.2.2.2))
    (Reg.and (Reg.all (fun x : Data A => x.1.2 = true ∨ x.2.2.2 = true → view x.2.1 = view x.1.1))
    (Reg.and (Reg.triple (fun x y z : Data A => x.1.2 = true →
      A.delta x.2.1 a (if d then y.2.2.1 else b) (if d then b else z.2.2.1) = true))
    (Reg.and (Reg.triple (fun x y z : Data A => x.2.2.2 = true →
      A.delta x.2.1 x.2.2.1 y.2.2.1 z.2.2.1 = true))
    (Reg.and (Reg.fair (fun x : Data A => if x.2.2.2 then A.priority x.2.2.1 else 0))
      (Reg.every (Listing.fin r) (score A hit μ)))))))

omit [∀ i, DecidablePred (hit i)] in
theorem side_fair {δ : Word.Ray} {i : Nat} {side : Addr → Bool} (state : A.Assignment)
    (eq : ∀ u, side u = true ↔ sideRoot δ i <+: u) :
    (∀ η : Word.Ray, MaxEven (fun j => if side (Odd.pref η j) then A.priority (state (Odd.pref η j)) else 0)) ↔
      ∀ η : Word.Ray, sideRoot δ i <+: Odd.pref η (i+1) →
        MaxEven (fun j => A.priority (state (Odd.pref η j))) := by
  constructor
  · intro h η through
    apply maxEven_agree_after (h η) (n := i+1)
    intro j hj
    rw [ite_eq_left ((eq _).mpr (through.trans (Interval.pref_prefix η hj)))]
  · intro h η
    by_cases through : sideRoot δ i <+: Odd.pref η (i+1)
    · apply maxEven_agree_after (h η through) (n := i+1)
      intro j hj
      rw [ite_eq_left ((eq _).mpr (through.trans (Interval.pref_prefix η hj)))]
    · apply maxEven_agree_after Reg.zero (n := i+1)
      intro j hj
      rw [ite_eq_right]
      intro hit
      exact through (Interval.prefix_order ((eq _).mp hit) (Interval.pref_prefix η hj) (by simp [sideRoot]))


omit [∀ i, DecidablePred (hit i)] in
theorem valid_iff (t : InputTree m) (δ : Word.Ray) (i : Nat) :
    (∃ x, Valid A view hit (δ i) a b μ (fun u => (t u,Reg.pin (Odd.pref δ i) u)) x) ↔
      (edgeRelation A view t hit δ i).has a μ b = true := by
  classical
  rw [edgeRelation_iff]
  let w := Odd.pref δ i
  let s := sideRoot δ i
  have ne {u} (h : s <+: u) : u ≠ w := by
    have le := h.length_le
    simp [s,sideRoot] at le
    rintro rfl
    simp [w] at le; omega
  constructor
  · rintro ⟨x,cone,vis,rule,legal,fair,mask⟩
    have side : ∀ u, (x u).2.2 = true ↔ s <+: u :=
      (Reg.subtree_iff (!δ i) w _).mp cone
    have self : Reg.pin w w = true := Reg.pin_iff.mpr rfl
    let e : EdgeChoice A view t δ i a b := {
      letter := (x w).1
      sameVisible := vis _ (.inl self)
      sideLetters := fun u => (x u).1
      sideState := fun u => (x u).2.1
      sideVisible := fun u h => vis _ (.inr ((side u).mpr h))
      sideLegal := fun u h => legal _ ((side u).mpr h)
      sideParity := (side_fair A (fun u => (x u).2.1) (δ := δ) (i := i) side).mp fair
      move := by
        have h := rule w self
        cases dir : δ i <;> simpa [sideRoot,dir,w] using h }
    refine ⟨e,fun j => (mask j).trans ?_⟩
    constructor
    · rintro ⟨u,h,scores⟩
      rcases h with p|q
      · have atW : u = w := Reg.pin_iff.mp p
        subst u; exact .inl scores
      · exact .inr ⟨u,(side u).mp q,scores⟩
    · rintro (yes|⟨u,h,yes⟩)
      · exact ⟨w,.inl self,yes⟩
      · exact ⟨u,.inr ((side u).mpr h),yes⟩
  · rintro ⟨e,h⟩
    let x (u : Addr) : Guess A :=
      (if u = w then e.letter else e.sideLetters u,e.sideState u,decide (s <+: u))
    have side (u) : (x u).2.2 = true ↔ s <+: u := decide_eq_true_iff
    have source : (x w).1 = e.letter := by simp [x]
    have other (u) (ok : s <+: u) : (x u).1 = e.sideLetters u := by simp [x,ne ok]
    refine ⟨x,(Reg.subtree_iff (!δ i) w _).mpr side,?_,?_,?_,
      (side_fair A (fun u => (x u).2.1) (δ := δ) (i := i) side).mpr e.sideParity,?_⟩
    · rintro u (pin|inS)
      · have atW : u = w := Reg.pin_iff.mp pin
        subst u
        rw [source]; exact e.sameVisible
      · have yes := (side u).mp inS
        rw [other u yes]; exact e.sideVisible u yes
    · intro u pin
      have atW : u = w := Reg.pin_iff.mp pin
      subst u
      rw [source]
      have move := e.move
      cases dir : δ i <;> simpa [x,sideRoot,dir,w] using move
    · intro u inS
      have yes := (side u).mp inS
      rw [other u yes]
      exact e.sideLegal u yes
    · intro j
      refine (h j).trans ?_
      constructor
      · rintro (yes|⟨u,ok,yes⟩)
        · exact ⟨w,.inl (Reg.pin_iff.mpr rfl),by rwa [source]⟩
        · exact ⟨u,.inr ((side u).mpr ok),by rwa [other u ok]⟩
      · rintro ⟨u,pin|inS,yes⟩
        · have atW : u = w := Reg.pin_iff.mp pin
          subst u
          rw [source] at yes
          exact .inl yes
        · have ok := (side u).mp inS
          rw [other u ok] at yes
          exact .inr ⟨u,ok,yes⟩

end Cost.Prefix.Edge
