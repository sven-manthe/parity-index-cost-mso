import Index.SectionWord

/-!
Winning a block after a safe lower prefix. A strategy may be spliced in
after an actual exit, even with its first lower label changed. Its first
hit, including the raw test and successor set, must be preserved.
-/
namespace Index.HitGame.Section
open Factor

variable {G : Game} {K d b : Nat} {t : Tree G} {A : Family G K d}
    {c : Config G K d} {w : History G}

def test (t : Tree G) (A : Family G K d) (z : Fin (K^d)) (x : Pos G)
    (u : Pending G) (a : Offer G) :=
  top a → ∀ r, listed t x a r →
    ∃ lt : charge t (K := K) (d := d) z u x a < K^d,
      ¬A ⟨nextPos t x a r,none,⟨_,lt⟩⟩

/-- Block guarantees with an existing prefix for the factor tests. -/
def after (t : Tree G) (b : Nat) (A : Family G K d) (c : Config G K d)
    (w : History G) (σ : Eve G) :=
  (∀ v x u, lower t c σ v x u →
    Safe t b (w ++ v) ∧ ∃ a, enabled t x a ∧ σ v x = some a ∧
      test t A c.raw x u a) ∧
  ∀ π, Infinite (lower t c σ) π → Parity π

private def first (a : Offer G) (τ : Reply G → Eve G) : Eve G
  | [], _ => some a
  | s::v, x => τ s.2.2 v x

private theorem after_first (hs : Safe t b w) (a : Offer G) (en : enabled t c.pos a)
    (hit : test t A c.raw c.pos c.pending a)
    (cont : ¬top a → ∀ r, listed t c.pos a r → ∃ τ,
      after t b A (advance t c.raw c.pos c.pending a r)
        (w ++ [(c.pos,a,r)]) τ) :
    ∃ σ, after t b A c w σ := by
  classical
  have pick (r : Reply G) : ∃ τ, ¬top a → listed t c.pos a r →
      after t b A (advance t c.raw c.pos c.pending a r) (w ++ [(c.pos,a,r)]) τ := by
    by_cases h : ¬top a ∧ listed t c.pos a r
    · obtain ⟨τ,hτ⟩ := cont h.1 r h.2
      exact ⟨τ,fun _ _ => hτ⟩
    exact ⟨fun _ _ => none,fun l r => False.elim (h ⟨l,r⟩)⟩
  let τ r := Classical.choose (pick r)
  have rest {v x u} (p : lower t c (first a τ) v x u) :
      (v = [] ∧ x = c.pos ∧ u = c.pending) ∨
      ∃ r y, v = (c.pos,a,r) :: y ∧ ¬top a ∧ listed t c.pos a r ∧
        lower t (advance t c.raw c.pos c.pending a r) (τ r) y x u := by
    induction p with
    | start => exact .inl ⟨rfl,rfl,rfl⟩
    | @extend v x u m r j _ he ho hr hj ih =>
      rcases ih with ⟨rfl,rfl,rfl⟩|⟨s,y,rfl,hl,hr',p⟩
      · have e : a = m := Option.some.inj ho.1
        subst m
        subst j
        exact .inr ⟨r,[],rfl,ho.2,hr,.start⟩
      exact .inr ⟨s,y ++ [(x,m,r)],rfl,hl,hr',.extend p he ho hr hj⟩
  refine ⟨first a τ,?_,?_⟩
  · intro v x u p
    rcases rest p with ⟨rfl,rfl,rfl⟩|⟨s,y,rfl,hl,hr,p'⟩
    · exact ⟨by simpa using hs,a,en,rfl,hit⟩
    obtain ⟨safe,legal⟩ := (Classical.choose_spec (pick s) hl hr).1 y x u p'
    exact ⟨by simpa using safe,legal⟩
  · intro π inf
    have tail (n : Nat) : ¬top a ∧ listed t c.pos a (π 0).2.2 ∧
        ∃ x u, lower t (advance t c.raw c.pos c.pending a (π 0).2.2) (τ (π 0).2.2)
          ((List.range n).map (fun i => π (i+1))) x u := by
      obtain ⟨x,u,p⟩ := inf (n+1)
      rw [List.range_succ_eq_map,List.map_cons,List.map_map] at p
      rcases rest p with ⟨h,_⟩|⟨r,y,e,hl,hr,p'⟩
      · contradiction
      obtain ⟨ez,ey⟩ := List.cons.inj e
      rw [ez]
      exact ⟨hl,hr,x,u,ey.symm ▸ p'⟩
    have h := tail 0
    have par := (Classical.choose_spec (pick _) h.1 h.2.1).2
      (fun i => π (i+1)) (fun n => (tail n).2.2)
    exact parity_of_tail par 1 (fun i => by rw [Nat.add_comm])


private theorem cut_first (hw : 0 < G.width) (he : (G.lo + G.width)%2 = 0)
    (wf : free w) (hs : Safe t b w) (a : Offer G)
    {σ : Eve G} (win : after t b A c [] σ)
    (enabledA : enabled t c.pos a) (play : σ [] c.pos = some a)
    (lowA : ¬top a) (r : Reply G) (hr : listed t c.pos a r) :
    ∃ τ, after t b A (advance t c.raw c.pos c.pending (reset a) r)
      (w ++ [(c.pos,reset a,r)]) τ := by
  let old : Step G := (c.pos,a,r)
  let next := advance t c.raw c.pos c.pending (reset a) r
  let τ : Eve G := fun v x => σ (old::v) x
  have original {v x u} (p : lower t next τ v x u) : lower t c σ (old::v) x u := by
    induction p with
    | start => exact .extend .start enabledA ⟨play,lowA⟩ hr rfl
    | extend _ en offer listed eq ih => exact .extend ih en offer listed eq
  refine ⟨τ,?_,?_⟩
  · intro v x u p
    obtain ⟨safe,legal⟩ := win.1 _ _ _ (original p)
    have tail : Safe t b v := Safe.tail (x := [old]) safe
    have joined := join_reset hw he wf (lower_free p) hs tail c.pos a r
    exact ⟨by simpa using joined,legal⟩
  · intro π inf
    let ρ : Nat → Step G := fun n => Nat.casesOn n old π
    have full : Infinite (lower t c σ) ρ := by
      intro n
      cases n with
      | zero => exact ⟨_,_,.start⟩
      | succ n =>
        obtain ⟨x,u,p⟩ := inf n
        rw [List.range_succ_eq_map,List.map_cons,List.map_map]
        exact ⟨x,u,original p⟩
    obtain ⟨e,even,recurs,n,bound⟩ := win.2 ρ full
    refine ⟨e,even,?_,n,?_⟩
    · intro m
      obtain ⟨i,hi,hit⟩ := recurs (m+1)
      cases i with
      | zero => omega
      | succ i => exact ⟨i,by omega,hit⟩
    · intro i hi
      exact bound (i+1) (by omega)

/-- On entry into a winning block, keep the first hit or raise the
first lower label to the greatest lower label. Terminal offers have
no completed pair and impose no charge. -/
theorem splice (hw : 0 < G.width) (he : (G.lo + G.width)%2 = 0)
    (wf : free w) (hs : Safe t b w) (win : wins t b A c) :
    ∃ σ, after t b A c w σ := by
  obtain ⟨σ,good,par⟩ := win
  obtain ⟨_,a,en,play,hit⟩ := good _ _ _ .start
  by_cases high : top a
  · exact after_first hs a en hit (fun no => False.elim (no high))
  apply after_first hs (reset a) en (fun h => False.elim (reset_low hw a h))
  intro _ r hr
  exact cut_first hw he wf hs a (σ := σ) ⟨good,par⟩ en play high r hr

/-- At every member of an entire section there is a retained reply
to each enabled move. The predicate A need not be a rank stage. -/
theorem retained (hw : 0 < G.width) (he : (G.lo + G.width)%2 = 0)
    (bad : losing t b A c) (a : Offer G) (en : enabled t c.pos a) :
    ∃ r, listed t c.pos a r ∧ losing t b A (advance t c.raw c.pos c.pending a r) := by
  apply Classical.byContradiction
  intro no
  apply bad
  suffices ∃ σ, after t b A c [] σ by
    obtain ⟨σ,good,par⟩ := this
    exact ⟨σ,good,par⟩
  apply after_first (empty_safe t b) (reset a) en
    (fun h => False.elim (reset_low hw a h))
  intro _ r hr
  have win : wins t b A (advance t c.raw c.pos c.pending a r) :=
    Classical.byContradiction (fun h => no ⟨r,hr,h⟩)
  obtain ⟨τ,good,par⟩ := win
  refine ⟨τ,?_,par⟩
  intro v x u p
  obtain ⟨safe,legal⟩ := good _ _ _ p
  exact ⟨join_reset hw he (by simp [free]) (lower_free p) (empty_safe t b)
    safe c.pos a r,legal⟩

end Index.HitGame.Section
