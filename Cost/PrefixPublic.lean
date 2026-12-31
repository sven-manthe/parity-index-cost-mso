import Cost.PrefixReturns

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l d : Nat} {A : Aut l} {V : Type} {visible : Fin l → V}
variable {t t' : InputTree l} {δ η : Word.Ray}

def SameVisible (visible : Fin l → V) (t t' : InputTree l) :=
  ∀ u, visible (t u) = visible (t' u)

theorem SameVisible.symm (h : SameVisible visible t t') : SameVisible visible t' t :=
  fun u => (h u).symm

def EdgeChoice.rebase {i : Nat} {q q' : A.Q}
    (a : EdgeChoice A visible t δ i q q') (same : SameVisible visible t t') :
    EdgeChoice A visible t' δ i q q' where
  letter := a.letter
  sameVisible := a.sameVisible.trans (same _)
  sideLetters := a.sideLetters
  sideState := a.sideState
  sideVisible := fun u hu => (a.sideVisible u hu).trans (same u)
  sideLegal := a.sideLegal
  sideParity := a.sideParity
  move := a.move

def PathChoice.rebase {u v : Nat} {q q' : A.Q}
    (p : PathChoice A visible t δ u v q q') (same : SameVisible visible t t') :
    PathChoice A visible t' δ u v q q' where
  state := p.state
  start := p.start
  finish := p.finish
  edge := fun i lo hi => (p.edge i lo hi).rebase same

theorem loop_rebase {u v : Nat} {q : A.Q} {hit : Fin l → Prop}
    (same : SameVisible visible t t') :
    Loop visible t δ u v q hit ↔ Loop visible t' δ u v q hit := by
  constructor
  · rintro ⟨p,i,h⟩
    exact ⟨p.rebase same,i,h⟩
  · rintro ⟨p,i,h⟩
    exact ⟨p.rebase same.symm,i,h⟩

theorem absorbs_rebase {hit : Fin l → Prop} {color : Nat → Option (Fin d)} (same : SameVisible visible t t')
    (h : Absorbs visible t δ color A hit) : Absorbs visible t' δ color A hit := by
  intro c u v w ret vw group q
  rw [← loop_rebase same,← loop_rebase same]
  exact h c u v w ret vw group q

theorem event_rebase {color : Nat → Option (Fin d)} {c : Fin d} {q : A.Q} {hit : Fin l → Prop}
    {i : Nat} (same : SameVisible visible t t') :
    IsEvent color c q hit i visible t δ ↔ IsEvent color c q hit i visible t' δ := by
  simp only [IsEvent,loop_rebase same]

theorem passing_rebase {color : Nat → Option (Fin d)} {hit : Fin l → Prop}
    {mark : Fin d → A.Q → Nat → Prop} {state : Nat → A.Q} {u v : Nat}
    (same : SameVisible visible t t') :
    Passing visible t δ color hit mark state u v ↔
      Passing visible t' δ color hit mark state u v := by
  simp only [Passing,loop_rebase same]

theorem sparse_congr {a : Nat} {P Q mark : Nat → Prop} (eq : ∀ i, P i ↔ Q i)
    (h : Sparse a P mark) : Sparse a Q mark :=
  ⟨fun i hi => (eq i).mp (h.1 i hi),fun u v lt hu hv => by
    rw [← tally_congr (fun i _ _ => eq i)]
    exact h.2 u v lt hu hv⟩

theorem dense_congr {a : Nat} {P Q mark : Nat → Prop} (eq : ∀ i, P i ↔ Q i)
    (h : Dense a P mark) : Dense a Q mark :=
  ⟨fun i hi => (eq i).mp (h.1 i hi),fun u v le => by
    exact h.2 u v (Nat.le_trans le (Nat.le_of_eq (tally_congr (fun i _ _ => (eq i).symm))))⟩

theorem pref_agree_down {j n : Nat} (same : pref δ n = pref η n) (le : j ≤ n) :
    pref δ j = pref η j := by
  have p := Interval.pref_prefix δ le
  rw [same] at p
  have q := Interval.prefix_order p (Interval.pref_prefix η le) (by simp)
  exact q.eq_of_length (by simp)

theorem ray_agree_down {j n : Nat} (same : pref δ n = pref η n) (lt : j < n) :
    δ j = η j := by
  have p : pref δ n <+: pref η n := ⟨[],by simpa using same⟩
  have h := p.getElem (i := j) (by simpa using lt)
  simpa using h

/-- All edge choices before a fixed cut depend only on the prefix
ending at that cut. -/
def EdgeChoice.same_ray {i : Nat} {q q' : A.Q} (a : EdgeChoice A visible t δ i q q')
    (addr : pref δ i = pref η i) (dir : δ i = η i) : EdgeChoice A visible t η i q q' where
  letter := a.letter
  sameVisible := by simpa only [addr] using a.sameVisible
  sideLetters := a.sideLetters
  sideState := a.sideState
  sideVisible := by simpa only [sideRoot,addr,dir] using a.sideVisible
  sideLegal := by simpa only [sideRoot,addr,dir] using a.sideLegal
  sideParity := by simpa only [sideRoot,addr,dir] using a.sideParity
  move := by simpa only [sideRoot,addr,dir] using a.move

private theorem score_same_ray {i : Nat} {q q' : A.Q} (a : EdgeChoice A visible t δ i q q')
    (addr : pref δ i = pref η i) (dir : δ i = η i) (hit : Fin l → Prop) :
    (a.same_ray addr dir).scores hit ↔ a.scores hit := by
  simp only [EdgeChoice.scores,EdgeChoice.same_ray,sideRoot,addr,dir]

theorem loop_same_cut {u v : Nat} {q : A.Q} {hit : Fin l → Prop}
    (same : pref δ v = pref η v) :
    Loop visible t δ u v q hit ↔ Loop visible t η u v q hit := by
  have transfer {δ η : Word.Ray} (same : pref δ v = pref η v) :
      Loop visible t δ u v q hit → Loop visible t η u v q hit := by
    rintro ⟨p,i,lo,hi,h⟩
    refine ⟨{
      state := p.state
      start := p.start
      finish := p.finish
      edge := fun i lo hi => (p.edge i lo hi).same_ray
        (pref_agree_down same (Nat.le_of_lt hi)) (ray_agree_down same hi)
    },i,lo,hi,?_⟩
    exact (score_same_ray _ (pref_agree_down same (Nat.le_of_lt hi)) (ray_agree_down same hi) hit).mpr h
  exact ⟨transfer same,transfer same.symm⟩

theorem returns_same_cut {color : Addr → Option (Fin d)} {c : Fin d} {u v : Nat}
    (same : pref δ v = pref η v) :
    Return (fun i => color (pref δ i)) c u v ↔ Return (fun i => color (pref η i)) c u v := by
  have transfer {δ η : Word.Ray} (same : pref δ v = pref η v) :
      Return (fun i => color (pref δ i)) c u v → Return (fun i => color (pref η i)) c u v := by
    rintro ⟨lt,⟨cu,cv,g⟩,no⟩
    refine ⟨lt,⟨by simpa only [pref_agree_down same (Nat.le_of_lt lt)] using cu,
      by simpa only [same] using cv,?_⟩,?_⟩
    · intro j lo hi e h
      exact g j lo hi e (by simpa only [pref_agree_down same (Nat.le_of_lt hi)] using h)
    · intro j lo hi h
      exact no j lo hi (by simpa only [pref_agree_down same (Nat.le_of_lt hi)] using h)
  exact ⟨transfer same,transfer same.symm⟩

theorem event_same_cut {color : Addr → Option (Fin d)} {c : Fin d} {q : A.Q} {hit : Fin l → Prop}
    {v : Nat} (same : pref δ v = pref η v) :
    IsEvent (fun i => color (pref δ i)) c q hit v visible t δ ↔
      IsEvent (fun i => color (pref η i)) c q hit v visible t η := by
  simp only [IsEvent,returns_same_cut same,loop_same_cut same]

/-- The measured colors are shared at each public address. Absorption
is quantified over all branches, including branches not in the old run
witness selection. -/
structure TreeReturns (A : Aut l) (visible : Fin l → V) (t : InputTree l) (d : Nat) {r : Nat}
    (hit : Fin r → Fin l → Prop) where
  color : Addr → Option (Fin d)
  present : ∀ u : Addr, u ≠ [] → ∃ c, color u = some c
  absorbs : ∀ (i : Fin r) (δ : Word.Ray), Absorbs visible t δ (fun j => color (pref δ j)) A (hit i)

def TreeReturns.event {r : Nat} {hits : Fin r → Fin l → Prop} (R : TreeReturns A visible t d hits) (c : Fin d) (q : A.Q)
    (hit : Fin l → Prop) (x : Addr) :=
  ∃ δ : Word.Ray, ∃ v, pref δ v = x ∧ IsEvent (fun i => R.color (pref δ i)) c q hit v visible t δ

theorem TreeReturns.event_iff {r : Nat} {hits : Fin r → Fin l → Prop} (R : TreeReturns A visible t d hits) {c : Fin d} {q : A.Q}
    {hit : Fin l → Prop} {j : Nat} :
    R.event c q hit (pref δ j) ↔ IsEvent (fun i => R.color (pref δ i)) c q hit j visible t δ := by
  constructor
  · rintro ⟨η,k,eq,event⟩
    have same : k = j := by simpa using congrArg List.length eq
    subst k
    exact (event_same_cut eq).mp event
  · exact fun event => ⟨δ,j,rfl,event⟩

end Cost.Prefix
