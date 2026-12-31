import Cost.DomainDecision

/-! The last two examples in Appendix B. Letter 0 is live and letter 1
is the stop. In the first automaton states 0 and 1 record the incoming
direction, and state 2 checks the padding. In the second one both
directions of the single transition return to the same state. -/
namespace Index.Domain.ExamplesLarge
open Factor Round
open Factor.Odd (pref pref_succ)
open Cost.Prefix (addressRun addressRun_child maxEven_succ)

def next (a : Fin 2) (d : Bool) : Fin 3 :=
  if a = 1 then 2 else if d then 1 else 0

abbrev live : Aut 2 where
  states := 3
  initial q := decide (q = 0)
  priority q := q.val % 2
  delta a q x y := decide ((q = 2 → a = 1) ∧ x = next a false ∧ y = next a true)

def Padded (t : InputTree 2) :=
  ∀ u d, t u = 1 → t (u++[d]) = 1

def LiveLanguage (t : InputTree 2) :=
  Padded t ∧ ∀ δ : Word.Ray, (∀ i, t (pref δ i) = 0) →
    Eventually (fun i => δ i = false)

private theorem legal_step {t : InputTree 2} {r : live.Assignment}
    (h : ∀ u, live.delta (t u) (r u) (r (u++[false])) (r (u++[true]))) (u : Addr) :
    (r u = 2 → t u = 1) ∧ ∀ d, r (u++[d]) = next (t u) d := by
  have a := h u
  simp only [decide_eq_true_eq] at a
  exact ⟨a.1,fun d => by cases d; exact a.2.1; exact a.2.2⟩

private theorem padded_step {t : InputTree 2} {r : live.Assignment}
    (h : ∀ u, live.delta (t u) (r u) (r (u++[false])) (r (u++[true]))) : Padded t := by
  intro u d z
  apply (legal_step h _).1
  rw [(legal_step h _).2,z]
  rfl

private theorem from_live {q : Fin 3} (hq : q ≠ 2) (t : InputTree 2) :
    (fromState live q).accepts t ↔ LiveLanguage t := by
  constructor
  · rintro ⟨r,⟨_,step⟩,fair⟩
    refine ⟨padded_step step,fun δ all => ?_⟩
    obtain ⟨e,even,often,N,small⟩ := fair δ
    obtain ⟨i,_,hit⟩ := often 0
    change (r (pref δ i)).val % 2 = e at hit
    have zero : e = 0 := by omega
    refine ⟨N,fun j hj => ?_⟩
    have b := small (j+1) (by omega)
    change (r (pref δ (j+1))).val % 2 ≤ e at b
    rw [pref_succ,(legal_step step _).2,all,zero] at b
    cases dir : δ j
    · exact dir
    · rw [dir] at b
      exact False.elim ((by decide : ¬(next 0 true).val % 2 ≤ 0) b)
  · rintro ⟨pad,tail⟩
    let r : Addr → Fin 3 := addressRun q (fun u _ => next (t u))
    have go (u d) : r (u++[d]) = next (t u) d := addressRun_child ..
    have valid (u) (h : r u = 2) : t u = 1 := by
      induction u using Labeling.snocInd with
      | nil => exact (hq h).elim
      | snoc u d _ =>
        rw [go,next] at h
        split at h
        · exact pad u d (by assumption)
        · cases d <;> contradiction
    refine ⟨r,⟨by simp [fromState,r,addressRun],?_⟩,?_⟩
    · intro u
      simp only [fromState,live,decide_eq_true_eq]
      exact ⟨valid _,go _ _,go _ _⟩
    · intro δ
      have late : Eventually (fun j => (next (t (pref δ j)) (δ j)).val % 2 = 0) := by
        by_cases stays : ∀ i, t (pref δ i) = 0
        · obtain ⟨N,dir⟩ := tail δ stays
          exact ⟨N,fun j hj => by dsimp only; rw [stays,dir _ hj]; rfl⟩
        · obtain ⟨i,stop⟩ := Classical.not_forall.mp stays
          have later (j) (hj : i ≤ j) : t (pref δ j) = 1 := by
            induction hj with
            | refl => omega
            | step _ ih => rw [pref_succ]; exact pad _ _ ih
          exact ⟨i,fun j hj => by dsimp only; rw [later _ hj]; cases δ j <;> rfl⟩
      obtain ⟨N,zero⟩ := late
      change MaxEven (fun i => (r (pref δ i)).val % 2)
      apply maxEven_succ.mp
      simp only [pref_succ,go]
      exact ⟨0,rfl,fun n => ⟨N+n,by omega,zero _ (by omega)⟩,N,
        fun i hi => Nat.le_of_eq (zero i hi)⟩

theorem live_iff (t : InputTree 2) : live.accepts t ↔ LiveLanguage t :=
  from_live (q := 0) (by decide) t

private def stop : InputTree 2 := fun _ => 1

private theorem stop_accepted (q : Fin 3) (hq : q ≠ 2) :
    (fromState live q).accepts stop := by
  exact (from_live hq _).mpr ⟨fun _ _ _ => rfl,fun _ h =>
    ((by decide : (1 : Fin 2) ≠ 0) (h 0)).elim⟩

private theorem live_varies (q : Fin 3) (hq : q ≠ 2) : varies live q := by
  have step : live.delta 0 q 0 1 := by simp [hq,next]
  apply (varies_iff ..).mpr
  exact ⟨stop,_,stop_accepted q hq,
    graft_accepts live step (stop_accepted 0 (by decide)) (stop_accepted 1 (by decide)),
    fun eq => (by decide : (1 : Fin 2) ≠ 0) (congrFun eq [])⟩

private theorem fixed_padding : ¬ varies live 2 := by
  have fixed (t : InputTree 2) (h : (fromState live 2).accepts t) : t = stop := by
    obtain ⟨r,ok⟩ := h
    funext u
    induction u using Labeling.snocInd with
    | nil => exact (legal_step ok.1.2 []).1 (root_state live ok)
    | snoc u d ih => exact padded_step ok.1.2 u d ih
  intro yes
  obtain ⟨t,s,a,b,ne⟩ := (varies_iff ..).mp yes
  exact ne ((fixed t a).trans (fixed s b).symm)

section
variable {P : Aut 2} {q x y : P.Q} {a : Fin 2}

private theorem variable_iff : (tests P).schema.V q ↔ retained P q ∧ varies P q :=
  Bool.and_eq_true_iff

private theorem kept_initial (init : P.initial q) (ok : productive P q) : retained P q :=
  (retained_iff ..).mpr ⟨ok,q,init,.refl _⟩

private theorem kept_transition (src : retained P q) (l : productive P x) (r : productive P y)
    (step : P.delta a q x y) : (trim P).delta a q x y := by
  simp only [trim,Bool.and_eq_true]
  exact ⟨⟨⟨src,l⟩,r⟩,step⟩

private theorem observed (step : (trim P).delta a q x y) : (tests P).schema.T q x y :=
  List.any_eq_true.mpr ⟨a,List.mem_finRange _,step⟩

private theorem loop {n} {S : Schema n} {u} (edge : S.Edge u u) (zero : S.color u = 0) :
    S.Even u u := by
  exact ⟨fun _ => u,0,1,0,by decide,rfl,rfl,rfl,rfl,⟨0,by decide,by decide,zero⟩,
    fun _ _ _ => ⟨edge,Nat.le_of_eq zero⟩⟩

end

private theorem live_kept :
    (trim live).delta 0 (0 : Fin 3) (0 : Fin 3) (1 : Fin 3) ∧
    (trim live).delta 0 (1 : Fin 3) (0 : Fin 3) (1 : Fin 3) := by
  have p : productive live 0 := (productive_iff ..).mpr ⟨_,stop_accepted 0 (by decide)⟩
  have r : productive live 1 := (productive_iff ..).mpr ⟨_,stop_accepted 1 (by decide)⟩
  have start : retained live 0 := kept_initial rfl p
  have left : (trim live).delta 0 (0 : Fin 3) (0 : Fin 3) (1 : Fin 3) :=
    kept_transition start p r (by decide)
  exact ⟨left,kept_transition (children live left).2 p r (by decide)⟩

theorem live_variable_iff (q : Fin 3) : (tests live).schema.V q ↔ q ≠ 2 := by
  rw [variable_iff]
  constructor
  · rintro ⟨_,v⟩ rfl
    exact fixed_padding v
  · intro neq
    have pair := children live live_kept.1
    refine ⟨?_,live_varies _ neq⟩
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · exact pair.1
    · exact pair.2

/-- At the left state the left child has an even self-loop and
the right child can return via the live transition back to the left. -/
theorem live_mixed : (tests live).noMixed = false := by
  apply Bool.eq_false_iff.mpr
  intro no
  obtain ⟨l,r⟩ := live_kept
  have lv := (live_variable_iff 0).mpr (by decide)
  have rv := (live_variable_iff 1).mpr (by decide)
  have even := loop (S := (tests live).schema) ⟨lv,lv,_,.inl (observed l)⟩ rfl
  exact ((tests live).noMixed_iff.mp no _ _ _ (observed l)).1 even rv
    (.step ⟨rv,lv,_,.inl (observed r)⟩ (.refl _))

/-- The selected child occurs as a source on the walk, or, for a
one-edge walk, is identical to the initial source. -/
private theorem right_excluded {q : Fin 3} (h : (tests live).schema.Even q (1 : Fin 3)) :
    False := by
  obtain ⟨r,i,j,e,lt,start,child,last,par,⟨k,_,_,peak⟩,steps⟩ := h
  change (r k).val % 2 = e at peak
  have zero : e = 0 := by omega
  have high : (r (i+1)).val % 2 ≤ e := by
    by_cases inside : i+1 < j
    · exact (steps (i+1) (by omega) inside).2
    rw [show i+1 = j by omega,last,← start]
    exact (steps i (Nat.le_refl _) lt).2
  rw [child,zero] at high
  exact (by decide : ¬(1 : Fin 3).val % 2 ≤ 0) high

theorem live_noDouble : (tests live).noDouble := by
  apply (tests live).noDouble_iff.mpr
  intro q x y tr _ even
  obtain ⟨a,step⟩ := Lower.retained_step tr
  have h := (trim_step live step).2.2.2
  simp only [decide_eq_true_eq] at h
  have eq : y = next a true := h.2.2
  rw [eq] at even
  unfold next at even
  split at even
  · obtain ⟨r,i,j,e,lt,_,child,_,_,_,steps⟩ := even
    have v := (steps i (Nat.le_refl _) lt).1.2.1
    rw [child] at v
    exact fixed_padding (variable_iff.mp v).2
  · exact right_excluded even

theorem live_every (a w : Nat) : Every live a w ↔ 3 ≤ a%2+w := by
  refine ⟨fun h => ?_,noDouble_interval live live_noDouble⟩
  apply Nat.le_of_not_gt
  intro small
  have two : Every live 0 2 := ((every_canonical live a w).mp h).mono (by omega) (by omega)
  exact Bool.eq_false_iff.mp live_mixed ((necessity live).mixed two)

theorem live_width : BoundedWidth live := noDouble_width live live_noDouble

theorem live_not_buchi : ¬ HasIndex live 1 1 :=
  fun h => Bool.eq_false_iff.mp live_mixed ((mixed_criterion live).mpr ⟨live_width,h⟩)

/-- All input trees over the two-letter alphabet. -/
abbrev full : Aut 2 where
  states := 1
  initial _ := true
  priority _ := 0
  delta _ _ _ _ := true

theorem full_accepts (t : InputTree 2) : full.accepts t :=
  ⟨fun _ => 0,⟨rfl,fun _ => rfl⟩,fun _ =>
    ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩⟩

theorem full_double : (tests full).noDouble = false := by
  have all (t : InputTree 2) : (fromState full 0).accepts t := by
    obtain ⟨r,h⟩ := full_accepts t
    have root : r [] = 0 := Subsingleton.elim _ _
    rw [← root]
    exact ⟨_,subtree full h []⟩
  have p : productive full 0 := (productive_iff ..).mpr ⟨_,all stop⟩
  have keep : retained full 0 := kept_initial rfl p
  have two : varies full 0 := (varies_iff ..).mpr ⟨_,_,all (fun _ => 0),all stop,
    fun eq => (by decide : (0 : Fin 2) ≠ 1) (congrFun eq [])⟩
  have v : (tests full).schema.V (0 : Fin 1) := variable_iff.mpr ⟨keep,two⟩
  have tr := observed (kept_transition keep p p (a := 0) rfl)
  have even := loop (S := (tests full).schema) ⟨v,v,_,.inl tr⟩ rfl
  exact Bool.eq_false_iff.mpr (fun h => (tests full).noDouble_iff.mp h _ _ _ tr even even)

theorem full_not_every (a w : Nat) : ¬ Every full a w :=
  fun h => Bool.eq_false_iff.mp full_double ((necessity full).double a w h)

theorem full_unbounded : ¬ BoundedWidth full :=
  fun h => Bool.eq_false_iff.mp full_double ((width_criterion full).mpr h)

end Index.Domain.ExamplesLarge
