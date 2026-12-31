import Index.SectionSplice

/-!
Loss of the restricted lower game throughout a successor section.
Up to an exit, the simulation remembers the augmented history. From
the first exit on it runs the chosen continuation on a fresh history.
Both memories belong only to the hypothetical unrestricted Eve strategy.
-/
namespace Index.HitGame.Section
open Factor

variable {G : Game} {K d : Nat}

private inductive Phase (G : Game) (K d : Nat) where
  | inside (u : Pending G) (v : History (game G))
  | outside (c : Config G K d) (σ : Eve G) (v : History G)

variable (t : Tree G) (b : Nat) (A : Family G K d) (z : Fin (K^d))

private noncomputable def continuation (c : Config G K d) (w : History G) : Eve G := by
  classical
  exact if h : ∃ σ, after t b A c w σ then Classical.choose h else fun _ _ => none

private theorem continuation_spec (c : Config G K d) (w : History G)
    (h : ∃ σ, after t b A c w σ) : after t b A c w (continuation t b A c w) := by
  unfold continuation
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private def record (u : Pending G) (s : Step G) : Step (game G) :=
  (place s.1 u,down s.2.1,s.2.2)

private noncomputable def update : Phase G K d → Step G → Phase G K d
  | .inside u v, s => by
    classical
    let y := advance t z s.1 u s.2.1 s.2.2
    exact if losing t b A y then .inside y.pending (v ++ [record u s])
      else .outside y (continuation t b A y (v.map project ++ [s])) []
  | .outside y σ v, s => .outside y σ (v ++ [s])

private def act (τ : Eve (game G)) : Phase G K d → Pos G → Option (Offer G)
  | .inside u v, x => (τ v (place x u)).map up
  | .outside _ σ v, x => σ v x

variable (c : Config G K d) (τ : Eve (game G))

private abbrev localReach :=
  Reach (tree t b A c.raw) (fun w x a => τ w x = some a)
    (fun _ _ _ _ _ => True) (place c.pos c.pending) ()

private def valid (w : History G) (x : Pos G) (u : Pending G) : Phase G K d → Prop
  | .inside u' v =>
    u = u' ∧ w = v.map project ∧ localReach t b A c τ v (place x u) ()
  | .outside y σ v =>
    y.raw = c.raw ∧ lower t y σ v x u ∧
      ∃ p, w = p ++ v ∧ after t b A y p σ

private noncomputable def phase (w : History G) : Phase G K d :=
  w.foldl (update t b A c.raw) (.inside c.pending [])

private noncomputable def strategy : Eve G :=
  fun w x => act τ (phase t b A c w) x

variable {t b A z c τ}

private theorem map_pairs (v : History (game G)) :
    v.map (colors (tree t b A z)) = (v.map project).map (colors t) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  exact Prod.ext (src_eq t b A z s) rfl

/-- Certify the last pair also when its actual reply leaves the section.
The source and target agree with those of a retained alternative. -/
private theorem exit_safe (hw : 0 < G.width) (he : (G.lo+G.width)%2 = 0)
    (good : ∀ v x i, localReach t b A c τ v x i →
      Safe (tree t b A c.raw) b v ∧
        ∃ a, enabled (tree t b A c.raw) x a ∧ τ v x = some a)
    {v x u} (p : localReach t b A c τ v (place x u) ())
    (a : Offer (game G)) (en : enabled (tree t b A c.raw) (place x u) a)
    (play : τ v (place x u) = some a) (r : Reply G) :
    Safe t b (v.map project ++ [(x,up a,r)]) := by
  obtain ⟨bad,en'⟩ := (enabled_iff t b A c.raw x u a).mp en
  obtain ⟨s,hs,kept⟩ := retained hw he bad (up a) en'
  have listed' := (listed_iff t b A c.raw x u a s).mpr ⟨hs,kept⟩
  have p' : localReach t b A c τ (v ++ [((place x u,a,s) : Step (game G))])
      (nextPos (tree t b A c.raw) (place x u) a s) () := .extend p en play listed' trivial
  apply same_pairs (good _ _ _ p').1
  rw [List.map_append,List.map_append,map_pairs (t := t) (b := b) (A := A) (z := c.raw)]
  congr 1
  simp only [List.map_cons,List.map_nil]
  congr 1
  have eq := src_eq t b A c.raw (place x u,a,s)
  rw [project_place] at eq
  exact Prod.ext eq rfl


private theorem simulate (hw : 0 < G.width) (he : (G.lo+G.width)%2 = 0)
    (good : ∀ v x i, localReach t b A c τ v x i →
      Safe (tree t b A c.raw) b v ∧
        ∃ a, enabled (tree t b A c.raw) x a ∧ τ v x = some a)
    {w x u} (p : lower t c (strategy t b A c τ) w x u) :
    valid t b A c τ w x u (phase t b A c w) := by
  induction p with
  | start => exact ⟨rfl,rfl,.start⟩
  | @extend w x u a r j p en offer hr hj ih =>
    subst j
    have actEq : act τ (phase t b A c w) x = some a := offer.1
    have free' := lower_free (show lower t c (strategy t b A c τ) (w ++ [(x,a,r)])
      (nextPos t x a r) (some (pendingMax u (src t x a))) from
      .extend p en offer hr rfl)
    rw [show phase t b A c (w ++ [(x,a,r)]) =
          update t b A c.raw (phase t b A c w) (x,a,r) by simp [phase]]
    cases eq : phase t b A c w with
    | outside y σ v =>
      rw [eq] at ih actEq
      obtain ⟨raw,p',l,hw',guar⟩ := ih
      exact ⟨raw,.extend p' en ⟨actEq,offer.2⟩ hr rfl,l,by simp [hw'],guar⟩
    | inside u' v =>
      rw [eq] at ih actEq
      obtain ⟨rfl,rfl,p'⟩ := ih
      obtain ⟨m,hm,play⟩ := (good _ _ _ p').2
      simp only [act,play,Option.map_some,Option.some.injEq] at actEq
      subst a
      simp only [update]
      split
      · rename_i kept
        have listed' := (listed_iff t b A c.raw x u m r).mpr ⟨hr,kept⟩
        have q : localReach t b A c τ (v ++ [((place x u,m,r) : Step (game G))])
            (nextPos (tree t b A c.raw) (place x u) m r) () :=
          .extend p' hm play listed' trivial
        rw [next_eq] at q
        simp only [valid,record,down_up,List.map_append,List.map_cons,List.map_nil,
          project_place]
        exact ⟨rfl,trivial,q⟩
      · rename_i exit
        have safe := exit_safe hw he good p' m hm play r
        have win : wins t b A (advance t c.raw x u (up m) r) :=
          Classical.byContradiction exit
        exact ⟨rfl,.start,_,(List.append_nil _).symm,
          continuation_spec t b A _ _ (splice hw he free' safe win)⟩

private theorem guarantees (hw : 0 < G.width)
    (good : ∀ v x i, localReach t b A c τ v x i →
      Safe (tree t b A c.raw) b v ∧
        ∃ a, enabled (tree t b A c.raw) x a ∧ τ v x = some a)
    {w x u m} (h : valid t b A c τ w x u m) :
    Safe t b w ∧ ∃ a, enabled t x a ∧ act τ m x = some a ∧ test t A c.raw x u a := by
  cases m with
  | inside u' v =>
    obtain ⟨rfl,rfl,p⟩ := h
    obtain ⟨safe,a,en,play⟩ := good _ _ _ p
    have en' := ((enabled_iff t b A c.raw x u a).mp en).2
    exact ⟨same_pairs safe (map_pairs _),up a,en',by simp [act,play],
      fun high => False.elim (low hw a high)⟩
  | outside y σ v =>
    obtain ⟨raw,p,l,rfl,good'⟩ := h
    rw [← raw]
    exact good'.1 v x u p


private def asRecord (m : Phase G K d) (s : Step G) : Step (game G) :=
  match m with
  | .inside u _ => record u s
  | .outside .. => record none s

private theorem parity (hw : 0 < G.width) (he : (G.lo+G.width)%2 = 0)
    (good : ∀ v x i, localReach t b A c τ v x i →
      Safe (tree t b A c.raw) b v ∧
        ∃ a, enabled (tree t b A c.raw) x a ∧ τ v x = some a)
    (par : ∀ π, Infinite (localReach t b A c τ) π → Parity π)
    (π : Nat → Step G)
    (inf : Infinite (lower t c (strategy t b A c τ)) π) : Parity π := by
  let run (n : Nat) := phase t b A c ((List.range n).map π)
  have succ (n : Nat) : run (n+1) = update t b A c.raw (run n) (π n) := by
    simp [run,phase,List.range_succ]
  have ok (n : Nat) : ∃ x u, valid t b A c τ ((List.range n).map π) x u (run n) := by
    obtain ⟨x,u,p⟩ := inf n
    exact ⟨x,u,simulate hw he good p⟩
  by_cases exits : ∃ k y σ, run k = .outside y σ []
  · obtain ⟨k,y,σ,hk⟩ := exits
    let ρ (i : Nat) := π (k+i)
    have tail (i : Nat) : run (k+i) = .outside y σ ((List.range i).map ρ) := by
      induction i with
      | zero => exact hk
      | succ i ih =>
        rw [← Nat.add_assoc,succ,ih,List.range_succ,List.map_append]
        rfl
    obtain ⟨x,u,p⟩ := ok k
    rw [hk] at p
    obtain ⟨_,_,_,_,guar⟩ := p
    apply parity_of_tail (guar.2 ρ ?_) k (fun _ => rfl)
    intro i
    obtain ⟨x',u',p'⟩ := ok (k+i)
    rw [tail] at p'
    exact ⟨x',u',p'.2.1⟩
  · let ρ (i : Nat) := asRecord (run i) (π i)
    have stays (n : Nat) : ∃ u, run n = .inside u ((List.range n).map ρ) := by
      induction n with
      | zero => exact ⟨c.pending,rfl⟩
      | succ n ih =>
        obtain ⟨u,hu⟩ := ih
        have en := succ n
        rw [hu] at en
        simp only [update] at en
        split at en
        · rw [en,List.range_succ,List.map_append]
          exact ⟨(advance t c.raw (π n).1 u (π n).2.1 (π n).2.2).pending,
            by simp [ρ,hu,asRecord]⟩
        · exact False.elim (exits ⟨n+1,_,_,en⟩)
    have localInf : Infinite (localReach t b A c τ) ρ := by
      intro n
      obtain ⟨x,u,p⟩ := ok n
      obtain ⟨u',hu⟩ := stays n
      rw [hu] at p
      exact ⟨_,_,p.2.2⟩
    apply parity_of_tail (par ρ localInf) 0
    intro i
    obtain ⟨_,_,p⟩ := inf (i+1)
    have hl := lower_free p (π i) (by simp [List.range_succ])
    obtain ⟨u,hu⟩ := stays i
    rw [Nat.zero_add]
    unfold ρ
    rw [hu]
    exact congrArg (fun a => G.lo + a.2.val) (up_down hl).symm

/-- In a section at any raw value there is no winning Eve strategy
in the restricted game at the block cap. The whole region P(A) is
covered even if A is arbitrary. -/
theorem no_win (hw : 0 < G.width) (he : (G.lo+G.width)%2 = 0)
    (bad : losing t b A c) :
    ¬ EveWins (tree t b A c.raw) (place c.pos c.pending) b := by
  rintro ⟨τ,good,par⟩
  apply bad
  exact ⟨strategy t b A c τ,fun _ _ _ p =>
    guarantees hw good (simulate hw he good p),parity hw he good par⟩

/-- The same result directly in terms of an annotated position. -/
theorem no_win_at (hw : 0 < G.width) (he : (G.lo+G.width)%2 = 0)
    {x : Pos (game G)} (bad : losing t b A (config z x)) :
    ¬ EveWins (tree t b A z) x b := by
  simpa only [place_config] using! no_win hw he bad

theorem has_reply (hw : 0 < G.width) (he : (G.lo+G.width)%2 = 0)
    {x : Pos (game G)} {a : Offer (game G)} (en : enabled (tree t b A z) x a) :
    ∃ r, listed (tree t b A z) x a r := by
  rw [← place_config z x] at en ⊢
  obtain ⟨bad,en'⟩ := (enabled_iff ..).mp en
  obtain ⟨r,hr,ret⟩ := retained hw he bad (up a) en'
  exact ⟨r,(listed_iff ..).mpr ⟨hr,ret⟩⟩

end Index.HitGame.Section
