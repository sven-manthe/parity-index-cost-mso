import Cost.DomainSingleton

/-! Appendix B, recognition at singleton states.

A legal run using trimmed transitions forces the unique input subtree at
each nonvariable state, even in the absence of parity for this run.
A second automaton can therefore stop checking parity there, provided
it accepts that tree from its current state. -/
namespace Index.Domain.Upper
open Factor
open Factor.Odd (pref pref_succ)
open Cost.Prefix (inhabitedTree inhabitedTree_iff)

variable {l : Nat} {P A : Aut l} {t : InputTree l}
  {ρ : P.Assignment} {σ : A.Assignment}

theorem fixed_child (legal : (trim P).Legal t ρ)
    (u : Addr) (fixed : varies P (ρ u) = false) (d : Bool) :
    varies P (ρ (u++[d])) = false := by
  have pair := singleton_children P (legal.2 u) fixed
  cases d
  · exact pair.1
  · exact pair.2

private theorem fixed_tree (legal : (trim P).Legal t ρ)
    {u : Addr} (fixed : varies P (ρ u) = false) {s}
    (ok : (fromState P (ρ u)).accepts s) : s = fun w => t (u++w) := by
  have split (u) (s) (one : varies P (ρ u) = false) (a : (fromState P (ρ u)).accepts s) :
      ∃ x y, (fromState P (ρ (u++[false]))).accepts x ∧
        (fromState P (ρ (u++[true]))).accepts y ∧ s = graft (t u) x y := by
    obtain ⟨_,hx,hy,leg⟩ := trim_step P (legal.2 u)
    have left := witness_accepts P _ hx
    have right := witness_accepts P _ hy
    refine ⟨_,_,left,right,Classical.byContradiction fun ne => ?_⟩
    exact Bool.eq_false_iff.mp one ((varies_iff P _).mpr
      ⟨_,_,a,graft_accepts P leg left right,ne⟩)
  funext w
  induction w generalizing s u with
  | nil =>
    obtain ⟨x,y,_,_,rfl⟩ := split _ _ fixed ok
    simp [graft]
  | cons d w ih =>
    obtain ⟨x,y,left,right,rfl⟩ := split _ _ fixed ok
    cases d
    · simpa only [graft,List.append_assoc,List.singleton_append] using
        ih (fixed_child legal u fixed false) left
    · simpa only [graft,List.append_assoc,List.singleton_append] using
        ih (fixed_child legal u fixed true) right

def compatible (P A : Aut l) (q : P.Q) (x : A.Q) :=
  inhabitedTree (meet (fromState P q) (fromState A x))

theorem compatible_iff (q : P.Q) (x : A.Q) :
    compatible P A q x ↔ ∃ s, (fromState P q).accepts s ∧ (fromState A x).accepts s := by
  simp only [compatible,inhabitedTree_iff,meet_iff]

/-- Define values at children from a value at the parent and its address. -/
private def descend {S : Type} (root : S) (step : Addr → S → Bool → S) : Addr → S
  | [] => root
  | d :: v => step v.reverse (descend root step v) d

private theorem descend_child {S : Type} (root : S) (step : Addr → S → Bool → S)
    (u : Addr) (d : Bool) :
    descend root step (u++[d]).reverse = step u (descend root step u.reverse) d := by
  simp [descend,List.reverse_append]

private theorem of_tail {p : Nat → Nat} (k : Nat) (ok : MaxEven (fun i => p (k+i))) :
    MaxEven p := by
  obtain ⟨e,even,often,n,small⟩ := ok
  refine ⟨e,even,?_,k+n,?_⟩
  · intro j
    obtain ⟨i,hi,hit⟩ := often j
    exact ⟨k+i,by omega,hit⟩
  · intro i hi
    simpa [show k+(i-k) = i by omega] using small (i-k) (by omega)

/-- Replace all first singleton subtrees simultaneously. The continuing
branches inherit the second run, including its whole transitions. -/
theorem finish (legal : (trim P).Legal t ρ) (allowed : A.Legal t σ)
    (common : ∀ u, varies P (ρ u) = false → compatible P A (ρ u) (σ u))
    (fair : ∀ d : Word.Ray, (∀ i, varies P (ρ (pref d i))) →
      MaxEven (fun i => A.priority (σ (pref d i)))) : A.accepts t := by
  have existsPatch (u : Addr) : ∃ α : A.Assignment, α [] = σ u ∧
      (varies P (ρ u) = false → (fromState A (σ u)).Accepting (fun v => t (u++v)) α) := by
    cases e : varies P (ρ u) with
    | true => exact ⟨fun _ => σ u,rfl,by simp⟩
    | false =>
      obtain ⟨s,h,α,a⟩ := (compatible_iff ..).mp (common u e)
      rw [fixed_tree legal e h] at a
      exact ⟨α,root_state A a,fun _ => a⟩
  obtain ⟨patch,good⟩ := Classical.axiomOfChoice existsPatch
  let step (u : Addr) (α : A.Assignment) (d : Bool) : A.Assignment :=
    if varies P (ρ u) then patch (u++[d]) else fun v => α (d::v)
  let r (u : Addr) := descend (patch []) step u.reverse
  let run (u : Addr) := r u []
  have child (u d) : r (u++[d]) =
      if varies P (ρ u) then patch (u++[d]) else fun v => r u (d::v) :=
    descend_child (patch []) step u d
  have fresh (u) (h : varies P (ρ u)) : r u = patch u := by
    induction u using Labeling.snocInd with
    | nil => rfl
    | snoc u d _ =>
      rw [child]
      cases e : varies P (ρ u)
      · rw [fixed_child legal u e d] at h
        contradiction
      · rfl
  have copied (u) (h : varies P (ρ u) = false) :
      (fromState A (run u)).Accepting (fun v => t (u++v)) (r u) := by
    have start (u) (eq : r u = patch u) (fixed : varies P (ρ u) = false) :
        (fromState A (run u)).Accepting (fun v => t (u++v)) (r u) := by
      unfold run
      rw [eq,(good u).1]
      exact (good u).2 fixed
    induction u using Labeling.snocInd with
    | nil => exact start _ rfl h
    | snoc u d ih =>
      cases e : varies P (ρ u) with
      | true => exact start _ (by rw [child,ite_eq_left e]) h
      | false =>
        have a := subtree _ (ih e) [d]
        unfold run
        rw [child,ite_eq_right (by simp [e])]
        simpa only [List.append_assoc,List.singleton_append,fromState] using a
  refine ⟨run,⟨?_,?_⟩,?_⟩
  · change A.initial (patch [] [])
    rw [(good []).1]
    exact allowed.1
  · intro u
    cases h : varies P (ρ u) with
    | true =>
      unfold run
      rw [fresh u h,child,child,ite_eq_left h,ite_eq_left h,(good _).1,(good _).1,(good _).1]
      exact allowed.2 u
    | false =>
      unfold run
      rw [child,child,ite_eq_right (by simp [h]),ite_eq_right (by simp [h])]
      simpa only [List.append_nil,List.nil_append,fromState] using (copied u h).1.2 []
  · intro d
    by_cases all : ∀ i, varies P (ρ (pref d i)) = true
    · simpa only [run,fresh _ (all _),(good _).1] using fair d all
    obtain ⟨k,h⟩ := Classical.not_forall.mp all
    have fixed := Bool.eq_false_iff.mpr h
    have along (i : Nat) : varies P (ρ (pref d (k+i))) = false ∧
        ∀ w, r (pref d (k+i)) w = r (pref d k) (pref (fun j => d (k+j)) i ++ w) := by
      induction i with
      | zero => exact ⟨fixed,fun _ => rfl⟩
      | succ i ih =>
        rw [← Nat.add_assoc,pref_succ]
        refine ⟨fixed_child legal _ ih.1 _,fun w => ?_⟩
        rw [child,ite_eq_right (by simp [ih.1]),pref_succ,List.append_assoc]
        exact ih.2 _
    apply of_tail k
    simp only [run,(along _).2,List.append_nil]
    exact (copied _ fixed).2 (fun j => d (k+j))
end Index.Domain.Upper
