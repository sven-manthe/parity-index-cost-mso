import Index.Payment.Streams

/-! Any winning policy at peak N can store just the charge. The
arena can have arbitrary slot and choice types, and its generator
need not be finite. Choose a reachable continuation of least rank
for each public vertex, slot and charge. -/
namespace Index.Payment.Binary
variable {Q S I M : Type} {G : Arena Q S I} {T : Policy Q M S I} {N : Nat}

def descent (G : Arena Q S I) (T : Policy Q M S I) (y x : Position Q M S) :=
  Reached G T x ∧ Walk G T x y true

theorem descent_wf (w : Wins G T N) : WellFounded (descent G T) := by
  classical
  constructor
  intro x
  apply Classical.byContradiction
  intro h
  let X := {x // ¬Acc (descent G T) x}
  have step (a : X) : ∃ b : X, descent G T b.val a.val := by
    apply Classical.byContradiction
    intro no
    apply a.property
    constructor
    intro y e
    exact Classical.byContradiction fun bad => no ⟨⟨y,bad⟩,e⟩
  obtain ⟨f,_,p⟩ := chain (X := fun _ => X) ⟨x,h⟩
    (R := fun _ a b => descent G T b.val a.val) (fun _ => step)
  exact w.2 ⟨fun i => (f i).val,(p 0).1,fun i => (p i).2⟩

private theorem least {A : Type} {r : A → A → Prop} (wf : WellFounded r) (P : A → Prop)
    (a : A) (ha : P a) : ∃ b, P b ∧ ∀ c, P c → rankLE wf b c := by
  classical
  induction a using (rankLT_wf wf).induction with
  | h a ih =>
    by_cases h : ∃ b, P b ∧ rankLT wf b a
    · obtain ⟨b,hb,l⟩ := h
      exact ih b l hb
    exact ⟨a,ha,fun c hc => (rankLE_or_rankLT wf a c).resolve_right (fun l => h ⟨c,hc,l⟩)⟩

abbrev Pick (Q S M : Type) := Address → Q → S → Nat → M

def chosen {L : Type} (f : Pick Q S M) (x : Position Q L S) :=
  Position.mk x.addr x.gen x.slot (f x.addr x.gen x.slot x.charge) x.charge

def Best (w : Wins G T N) (f : Pick Q S M) :=
  ∀ x, Reached G T x → Reached G T (chosen f x) ∧ rankLE (descent_wf w) (chosen f x) x

theorem best_exists (w : Wins G T N) : ∃ f, Best w f := by
  classical
  have pick (a : Address) (q : Q) (s : S) (n : Nat) :
      ∃ m : M, ∀ u, Reached G T ⟨a,q,s,u,n⟩ →
        Reached G T ⟨a,q,s,m,n⟩ ∧ rankLE (descent_wf w) ⟨a,q,s,m,n⟩ ⟨a,q,s,u,n⟩ := by
    let P (x : Position Q M S) := Reached G T x ∧ x.addr = a ∧ x.gen = q ∧
      x.slot = s ∧ x.charge = n
    by_cases h : ∃ x, P x
    · obtain ⟨x,hx⟩ := h
      obtain ⟨⟨_,_,_,m,_⟩,⟨r,rfl,rfl,rfl,rfl⟩,first⟩ := least (descent_wf w) P x hx
      exact ⟨m,fun u y => ⟨r,first _ ⟨y,rfl,rfl,rfl,rfl⟩⟩⟩
    exact ⟨T.init,fun u y => False.elim (h ⟨_,y,rfl,rfl,rfl,rfl⟩)⟩
  exact ⟨fun a q s n => Classical.choose (pick a q s n),
    fun x => Classical.choose_spec (pick x.addr x.gen x.slot x.charge) x.mem⟩

def chargeOnly (T : Policy Q M S I) (f : Pick Q S M) (N : Nat) : Policy Q (Fin (N+1)) S I where
  init := ⟨0,by omega⟩
  choose a q s n := T.choose a q s (f a q s n.val)
  update _ _ _ n e := ⟨min (action n.val e.op) N,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

variable {w : Wins G T N} {f : Pick Q S M}

def Good (G : Arena Q S I) (T : Policy Q M S I) (f : Pick Q S M)
    (x : Position Q (Fin (N+1)) S) :=
  x.mem.val = x.charge ∧ Reached G T (chosen f x)


theorem step_best (best : Best w f) {x : Position Q (Fin (N+1)) S} (good : Good G T f x)
    (b : I) :
    let y := play G (chargeOnly T f N) x b
    Good G T f y ∧ rankLE (descent_wf w) (chosen f y) (chosen f x) ∧
      (color G y = true → rankLT (descent_wf w) (chosen f y) (chosen f x)) := by
  intro y
  let z := play G T (chosen f x) b
  have edge : Walk G T (chosen f x) z (color G z) := .snoc (.nil _) b
  have reach := good.2.extend edge
  have cap := w.1 z reach
  obtain ⟨r,l⟩ := best z reach
  have eq : chosen f y = chosen f z := by
    simp only [chosen,y,z,play,chargeOnly,good.1]
    rfl
  have same : color G y = color G z := by
    simp only [color,y,z,play,chargeOnly,chosen,good.1]
    rfl
  unfold Good
  rw [eq,same]
  refine ⟨⟨?_,r⟩,rankLE_trans _ l ?_,fun h => rankLT_of_le_lt _ l ?_⟩
  · have a := Nat.min_eq_left cap
    simp only [y,play,chargeOnly,good.1]
    exact a
  · apply rankLE_of_descendants
    rintro u ⟨_,v⟩
    exact ⟨good.2,by simpa using edge.append v⟩
  · rw [h] at edge
    exact rankLT_of_step _ ⟨good.2,edge⟩

theorem best_walk (best : Best w f) {x y : Position Q (Fin (N+1)) S} {m}
    (good : Good G T f x) (p : Walk G (chargeOnly T f N) x y m) :
    Good G T f y ∧ rankLE (descent_wf w) (chosen f y) (chosen f x) ∧
      (m = true → rankLT (descent_wf w) (chosen f y) (chosen f x)) := by
  induction p with
  | nil => exact ⟨good,rankLE_refl ..,by simp⟩
  | snoc _ b ih =>
    obtain ⟨g,l,d⟩ := step_best best ih.1 b
    refine ⟨g,rankLE_trans _ l ih.2.1,?_⟩
    intro h
    rcases Bool.or_eq_true_iff.mp h with e|e
    · exact rankLT_of_le_lt _ l (ih.2.2 e)
    · exact rankLT_of_lt_le _ (d e) ih.2.1

theorem charge_suffices [Inhabited I] (win : Winner G T N) :
    ∃ U : Policy Q (Fin (N+1)) S I, Winner G U N := by
  have w := (winner_iff ..).mp win
  obtain ⟨f,best⟩ := best_exists w
  have init : Good G T f (start G (chargeOnly T f N)) :=
    ⟨rfl,(best (start G T) ⟨_,.nil _⟩).1⟩
  have all (x) (r : Reached G (chargeOnly T f N) x) : Good G T f x :=
    r.elim fun _ p => (best_walk best init p).1
  refine ⟨chargeOnly T f N,(winner_iff ..).mpr ⟨fun x r => w.1 _ (all x r).2,?_⟩⟩
  rintro ⟨z,r,walk⟩
  have ok (i) : Good G T f (z i) := by
    induction i with
    | zero => exact all _ r
    | succ i ih => exact (best_walk best ih (walk i)).1
  have fall (i) := (best_walk best (ok i) (walk i)).2.2 rfl
  suffices ∀ x, ∀ i, chosen f (z i) = x → False from this _ 0 rfl
  intro x
  induction x using (rankLT_wf (descent_wf w)).induction with
  | h x ih =>
    rintro i rfl
    exact ih _ (fall i) (i+1) rfl

theorem Winner.weaken {k} (win : Winner G T N) (le : N ≤ k) : Winner G T k :=
  fun r a => ⟨fun i => Nat.le_trans ((win r a).1 i) le,(win r a).2⟩

/-- On the explicit width-two board the least peak is N, even with
unrestricted private memory, whenever K ≥ N. -/
theorem optimal_peak {K} (h : 0 < N) (relax : N ≤ K) (P : Nat) :
    (∃ (M : Type) (T : Strategy (State N K) M), Winner (board h K) T P) ↔ N ≤ P := by
  constructor
  · rintro ⟨M,T,win⟩
    apply Nat.le_of_not_gt
    intro small
    obtain ⟨U,ok⟩ := charge_suffices win
    exact lower h U (Fin.castLE small) (fun _ _ e => Fin.ext (congrArg (@Fin.val N) e))
      ((winner_iff ..).mp (ok.weaken (by omega)))
  · intro le
    exact ⟨_,_,((winner_iff ..).mpr (upper h K)).weaken le⟩

/-- Even allowing an arbitrary correction of the exact optimal peak
does not give a uniform bound on the memory needed for width two. -/
theorem no_tradeoff (m : Nat) (α : Nat → Nat) :
    ∃ (Q : Type) (_ : Listing Q) (G : Board Q) (v : Nat),
      ((∀ P, (∃ (M : Type) (T : Strategy Q M), Winner G T P) ↔ v ≤ P) ∧
       ∀ T : Strategy Q (Fin m), ¬ Winner G T (α v)) := by
  let v := m+1
  let k := max v (α v)
  have h : 0 < v := Nat.zero_lt_succ _
  refine ⟨_,regular v k,board h k,v,optimal_peak h (Nat.le_max_left ..),?_⟩
  intro T ok
  exact lower h T Fin.castSucc (fun _ _ e => Fin.ext (congrArg (@Fin.val v) e))
    ((winner_iff ..).mp (ok.weaken (Nat.le_max_right ..)))

end Index.Payment.Binary
