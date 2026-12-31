import Cost.DomainContext

/-! Trim without renumbering. Unused states have neither initial
marks nor outgoing transitions, and are excluded by the variable flag. -/
namespace Index.Domain
open Factor

variable {l : Nat} (P : Aut l)

def live : Input P.states where
  transition q x y := productive P x && productive P y && (Input.ofAut P (productive P)).transition q x y
  variableState := productive P
  color := P.priority

def retained (q : P.Q) := productive P q &&
  (List.finRange P.states).any fun r => P.initial r && (live P).reachable r q

def trim : Aut l where
  states := P.states
  initial q := P.initial q && retained P q
  priority := P.priority
  delta a q x y := retained P q && productive P x && productive P y && P.delta a q x y

def tests := Input.ofAut (trim P) (fun q => retained P q && varies P q)

variable {q x y : P.Q} {a : Fin l} {t : InputTree l}

theorem retained_iff (q : P.Q) :
    retained P q ↔ productive P q ∧ ∃ r, P.initial r ∧ (live P).schema.Reach r q := by
  simp [retained,Input.reachable_iff,List.mem_finRange]

theorem live_iff (q x y : P.Q) : (live P).schema.T q x y ↔
    productive P x ∧ productive P y ∧ ∃ a, P.delta a q x y := by
  simp [Input.schema,live,Input.ofAut,List.mem_finRange,and_assoc]

theorem trim_step (h : (trim P).delta a q x y) :
    retained P q ∧ productive P x ∧ productive P y ∧ P.delta a q x y := by
  simpa only [trim,Bool.and_eq_true,and_assoc] using h

private theorem next_kept (h : retained P q) (e : (live P).schema.Edge q x) :
    retained P x := by
  obtain ⟨_,r,init,path⟩ := (retained_iff P q).mp h
  refine (retained_iff P x).mpr ⟨e.2.1,r,init,?_⟩
  clear h init
  induction path with
  | refl => exact .step e (.refl _)
  | step edge _ ih => exact .step edge (ih e e.1)

theorem children (h : (trim P).delta a q x y) : retained P x ∧ retained P y := by
  obtain ⟨hq,hx,hy,leg⟩ := trim_step P h
  have pq := ((retained_iff P _).mp hq).1
  have t := (live_iff P _ _ _).mpr ⟨hx,hy,a,leg⟩
  exact ⟨next_kept P hq ⟨pq,hx,y,.inl t⟩,next_kept P hq ⟨pq,hy,x,.inr t⟩⟩

theorem kept_run {ρ : P.Assignment} (ok : P.Accepting t ρ) (u : Addr) :
    retained P (ρ u) := by
  induction u using Labeling.snocInd with
  | nil => exact (retained_iff P _).mpr ⟨at_node P ok _,_,ok.1.1,.refl _⟩
  | snoc u d ih =>
    have step : (trim P).delta (t u) (ρ u) (ρ (u++[false])) (ρ (u++[true])) := by
      simp only [trim,Bool.and_eq_true]
      exact ⟨⟨⟨ih,at_node P ok _⟩,at_node P ok _⟩,ok.1.2 u⟩
    cases d
    · exact (children P step).1
    · exact (children P step).2

theorem trim_run (ρ : P.Assignment) : (trim P).Accepting t ρ ↔ P.Accepting t ρ := by
  constructor
  · intro h
    exact ⟨⟨(Bool.and_eq_true_iff.mp h.1.1).1,fun u => (trim_step P (h.1.2 u)).2.2.2⟩,h.2⟩
  · intro h
    refine ⟨⟨Bool.and_eq_true_iff.mpr ⟨h.1.1,kept_run P h []⟩,?_⟩,h.2⟩
    intro u
    simp only [trim,Bool.and_eq_true]
    exact ⟨⟨⟨kept_run P h _,at_node P h _⟩,at_node P h _⟩,h.1.2 u⟩

theorem trim_iff (t : InputTree l) : (trim P).accepts t ↔ P.accepts t :=
  exists_congr (trim_run P)

theorem tests_below {ρ : P.Assignment} (ok : P.Accepting t ρ) (u : Addr) :
    (tests P).schema.Legal (fun v => ρ (u++v)) ∧ (tests P).schema.Accept (fun v => ρ (u++v)) :=
  Input.below (trim P) (fun q => retained P q && varies P q) ((trim_run P ρ).mpr ok) u

end Index.Domain
