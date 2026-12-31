import Cost.DomainTrim

/-! Any path in the productive graph can be completed using regular
side trees. Only the finite path is fixed. The accepting run at the
endpoint is arbitrary and is copied intact. -/
namespace Index.Domain
open Factor

variable {l : Nat} (P : Aut l) {q x y : P.Q} {a : Fin l}

theorem root_state {t : InputTree l} {ρ : P.Assignment}
    (h : (fromState P q).Accepting t ρ) : ρ [] = q := of_decide_eq_true h.1.1

def Fills (q : P.Q) (c : Context l) (A : Aut l) (ident : A.states = P.states) :=
  ∀ t (ρ : P.Assignment), (fromState P q).Accepting t ρ →
    ∃ σ, A.Accepting (c.fill t) σ ∧ ∀ u, Fin.cast ident (σ (c.address ++ u)) = ρ u

theorem path_context (p : (live P).schema.Reach q x) :
    ∃ c, Fills P x c (fromState P q) rfl := by
  induction p with
  | refl => exact ⟨.hole,fun _ ρ h => ⟨ρ,h,fun _ => rfl⟩⟩
  | @step i j k edge _ ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨_,_,r,step|step⟩ := edge
    · obtain ⟨_,hr,a,leg⟩ := (live_iff P _ _ _).mp step
      obtain ⟨β,ok⟩ := witness_accepts P r hr
      refine ⟨.left a c _ (witness_generated P r hr),?_⟩
      intro t ρ h
      obtain ⟨α,acc,eq⟩ := hc t ρ h
      exact ⟨_,graft_run P leg acc ok,eq⟩
    · obtain ⟨hr,_,a,leg⟩ := (live_iff P _ _ _).mp step
      obtain ⟨α,ok⟩ := witness_accepts P r hr
      refine ⟨.right a _ (witness_generated P r hr) c,?_⟩
      intro t ρ h
      obtain ⟨β,acc,eq⟩ := hc t ρ h
      exact ⟨_,graft_run P leg ok acc,eq⟩

theorem access (h : retained P q) : ∃ c, Fills P q c P rfl := by
  obtain ⟨_,i,init,path⟩ := (retained_iff P _).mp h
  obtain ⟨c,hc⟩ := path_context P path
  refine ⟨c,?_⟩
  intro t ρ ok
  obtain ⟨σ,acc,eq⟩ := hc t ρ ok
  have e : σ [] = i := root_state P acc
  exact ⟨σ,⟨⟨e.symm ▸ init,acc.1.2⟩,acc.2⟩,eq⟩

theorem retained_spec (q : P.Q) : retained P q ↔
    ∃ t ρ u, P.Accepting t ρ ∧ ρ u = q := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := access P h
    obtain ⟨ρ,ok⟩ := witness_accepts P q ((retained_iff P q).mp h).1
    obtain ⟨σ,acc,eq⟩ := hc _ ρ ok
    have root : ρ [] = q := root_state P ok
    exact ⟨_,σ,c.address,acc,by simpa using (eq []).trans root⟩
  · rintro ⟨t,ρ,u,h,rfl⟩
    exact kept_run P h u

theorem trim_spec (a : Fin l) (q x y : P.Q) :
    (trim P).delta a q x y ↔
      ∃ t ρ u, P.Accepting t ρ ∧ t u = a ∧ ρ u = q ∧
        ρ (u++[false]) = x ∧ ρ (u++[true]) = y := by
  constructor
  · intro h
    obtain ⟨hq,hx,hy,leg⟩ := trim_step P h
    obtain ⟨c,hc⟩ := access P hq
    obtain ⟨α,left⟩ := witness_accepts P x hx
    obtain ⟨β,right⟩ := witness_accepts P y hy
    obtain ⟨σ,acc,eq⟩ := hc _ _ (graft_run P leg left right)
    have root : σ c.address = q := by simpa [graft] using eq []
    have label := c.recover (graft a (witness P x hx).tree (witness P y hy).tree) []
    have ex : α [] = x := root_state P left
    have ey : β [] = y := root_state P right
    exact ⟨_,σ,c.address,acc,by simpa [graft] using label,root,
      (eq [false]).trans ex,(eq [true]).trans ey⟩
  · rintro ⟨t,ρ,u,h,rfl,rfl,rfl,rfl⟩
    exact ((trim_run P ρ).mpr h).1.2 u

theorem singleton_children (h : (trim P).delta a q x y) (fixed : varies P q = false) :
    varies P x = false ∧ varies P y = false := by
  obtain ⟨_,hx,hy,leg⟩ := trim_step P h
  have one := Bool.eq_false_iff.mp fixed
  constructor
  · apply Bool.eq_false_iff.mpr
    intro many
    obtain ⟨s,t,hs,ht,ne⟩ := (varies_iff P _).mp many
    have right := witness_accepts P y hy
    exact one ((varies_iff P _).mpr ⟨_,_,graft_accepts P leg hs right,graft_accepts P leg ht right,
      fun eq => ne (funext fun u => congrFun eq (false::u))⟩)
  · apply Bool.eq_false_iff.mpr
    intro many
    obtain ⟨s,t,hs,ht,ne⟩ := (varies_iff P _).mp many
    have left := witness_accepts P x hx
    exact one ((varies_iff P _).mpr ⟨_,_,graft_accepts P leg left hs,graft_accepts P leg left ht,
      fun eq => ne (funext fun u => congrFun eq (true::u))⟩)

end Index.Domain
