import Cost.DomainPreimagePaths

/-! Restrict an accepting output run to the context entries. On
stopped paths all strictly later input nodes get the padding color. -/
namespace Index.Domain.Encoding.Preimage
open Factor Lower
open Factor.Odd (pref pref_succ)
open Cost.Prefix (addressRun addressRun_child)
variable {k l : Nat} (M : Map k l) (A : Aut l) (a w : Nat)

private theorem score {p : Piece A} (v : Addr) (pos : v ≠ [])
    (range : A.inside a w) :
    ∃ c : Fin (w+1), a+c.val = sweep (pr A p) v := by
  obtain ⟨i,_,hit⟩ := (sweep_peak (pr A p) v pos).1
  have b := range (p ([] ++ v.take i)).2
  change A.priority (p ([] ++ v.take i)).2 = sweep (pr A p) v at hit
  exact ⟨⟨sweep (pr A p) v-a,by omega⟩,by dsimp only; omega⟩

private theorem padded_next {s : InputTree k} (h : M.Padded s) {u : Addr}
    {F : Encoding.Fixed l} (stop : halt M (s u) = some F) (d : Bool) :
    halt M (s (u++[d])) = some F := by
  rw [h _ _ ((stop_iff ..).mp stop) u d rfl]
  exact stop

private theorem active_rank (s : InputTree k) (p : Piece A) (range : A.inside a w) :
    ∃ r : Addr → State A w, (r []).active ∧
      (∀ u, (r u).q = (p (route M s u)).2) ∧
      (∀ u d, (r (u++[d])).active = (halt M (s u)).isNone) ∧
      ∀ u d, halt M (s u) = none →
       color A a w (r (u++[d])) =
         sweep (pr A (below p (route M s u))) (path (M.frame (s u)) d) := by
  obtain ⟨c,eq⟩ := Classical.axiomOfChoice (fun u => Classical.axiomOfChoice
    (fun d => score A a w (p := below p (route M s u)) (path (M.frame (s u)) d)
      (path_pos _ _) range))
  let r (u : Addr) : State A w :=
    ⟨addressRun true (fun v _ _ => (halt M (s v)).isNone) u,
     (p (route M s u)).2,addressRun 0 (fun v _ d => c v d) u⟩
  refine ⟨r,rfl,fun _ => rfl,fun _ _ => by simp [r,addressRun_child],?_⟩
  intro u d h
  simp only [r,color,addressRun_child,h,Option.isNone_none,↓reduceIte]
  exact eq _ _

theorem read (range : A.inside a w) (s : InputTree k) {t : InputTree l}
    (exp : M.Expands s t) (ok : A.accepts t) : (preimage M A a w).accepts s := by
  obtain ⟨padOK,g,rfl,unfolding⟩ := exp
  obtain ⟨σ,acc⟩ := ok
  let p : Piece A := fun u => (fill M.access (g []) u,σ u)
  have done : Done A (σ []) p :=
    done_iff.mpr ⟨⟨by simp [fromState,p],acc.1.2⟩,acc.2⟩
  obtain ⟨root,start⟩ := table_read A M.access p _ (g []) done rfl
  obtain ⟨r,init,state,active,high⟩ := active_rank M A a w s p range
  have live (u) (go : halt M (s u) = none) : (r u).active := by
    induction u using Labeling.snocInd with
    | nil => exact init
    | snoc u d _ =>
      rw [active]
      cases e : halt M (s u)
      · rfl
      · rw [padded_next M padOK e d] at go; contradiction
  let sub (u) := below p (route M s u)
  have subok (u) : Done A (r u).q (sub u) := by
    rw [state]
    exact subdone A done _
  have here (u) (h : (r u).active) : labels A (sub u) = g u := by
    induction u using Labeling.snocInd with
    | nil => exact root
    | snoc u d ih =>
      have go : halt M (s u) = none := Option.isNone_iff_eq_none.mp ((active u d).symm.trans h)
      have eq := ih (live u go)
      rw [unfolding u,out,go] at eq
      unfold sub
      rw [route_child,below_append]
      exact (branch_read A _ _ _ (fun b => g (u++[b])) (subok u) eq).1 d
  apply (runs ..).mpr
  refine ⟨r,⟨init,σ [],acc.1.1,_,by rw [state]; exact start⟩,?_,?_⟩
  · intro u
    unfold Step
    cases e : halt M (s u) with
    | some F =>
      refine ⟨fun d => by rw [active,e]; rfl,fun h => ?_⟩
      have eq := here u h
      rw [unfolding u,out,e] at eq
      change labels A (sub u) = F.tree at eq
      rw [fixed_iff,← eq]
      exact ⟨_,done_iff.mp (subok u)⟩
    | none =>
      refine ⟨live u e,fun d => by rw [active,e]; rfl,?_⟩
      have eq := here u (live u e)
      rw [unfolding u,out,e] at eq
      have h := (branch_read A (M.frame (s u)) _ _ (fun b => g (u++[b])) (subok u) eq).2
      simp only [state,route_child,high u _ e] at h ⊢
      exact h
  · intro d
    by_cases all : ∀ i, halt M (s (pref d i)) = none
    · obtain ⟨δ,visits⟩ := ray M s d
      refine (records M s p d δ _ visits ?_).mp (done.2.2 _)
      intro i
      dsimp only
      rw [pref_succ,high _ _ (all i)]
    obtain ⟨j,h⟩ := Classical.not_forall.mp all
    obtain ⟨F,stop⟩ := Option.ne_none_iff_exists'.mp h
    have later (i) (hi : j ≤ i) : halt M (s (pref d i)) = some F := by
      induction hi with
      | refl => exact stop
      | step _ ih => rw [pref_succ]; exact padded_next M padOK ih _
    have tail (i) (hi : j+1 ≤ i) : color A a w (r (pref d i)) = pad a := by
      cases i with
      | zero => omega
      | succ i => simp [color,pref_succ,active,later i (by omega)]
    exact ⟨pad a,by unfold pad; split <;> omega,
      fun i => ⟨i+j+1,by omega,tail _ (by omega)⟩,j+1,fun i hi => Nat.le_of_eq (tail i hi)⟩

end Index.Domain.Encoding.Preimage
