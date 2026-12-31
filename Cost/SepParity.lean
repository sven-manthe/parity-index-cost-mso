import Cost.GenericCompiledPath
import Cost.PrefixGeometry

/-! Ordinary MSO on a fixed labelling. One quantified set selects the
nodes of a branch. Both recurrence and the eventual upper bound refer
to this same branch and the same even priority. -/

namespace Cost.Sep
open Index Index.Factor Cost.Syntax Cost.Generic
open Index.Factor.Odd (pref)

variable {V A : Type}

private def chosen {n : Nat} (i : Fin n) : FO (V ⊕ Fin 1) n :=
  .member i (.inr 0)

private def branch : FO (V ⊕ Fin 1) 0 :=
  .conj (.ex (.conj (.root 0) (chosen 0))) (.conj
    (FO.all ((chosen 0).implies (FO.some Listing.bool.elems (fun d =>
      .ex (.conj (.child 1 d 0) (chosen 0))))))
    (FO.all (FO.all (((chosen 1).conj (chosen 0)).implies
      (.disj (.ancestor 1 0) (.ancestor 0 1))))))

private theorem branch_iff (s : Addr → V → Bool) (X : Addr → Fin 1 → Bool) :
    branch.eval (fun u => Sum.elim (s u) (X u)) Fin.elim0 ↔
      ∃ δ : Word.Ray, ∀ u, X u 0 = true ↔ ∃ i, u = pref δ i := by
  have one (u r : Addr) : Fin.cases r (fun i => Fin.cases u Fin.elim0 i) (1 : Fin 2) = u := rfl
  simp [branch,chosen,FO.eval,Listing.bool.covers,one]
  constructor
  · rintro ⟨root,step,chain⟩
    let a : Nat → Addr := Nat.rec [] (fun _ u => u ++ [X (u++[true]) 0])
    let δ i := X (a i ++ [true]) 0
    have addr (i : Nat) : pref δ i = a i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Odd.pref_succ,ih]
    have active (i : Nat) : X (pref δ i) 0 = true := by
      rw [addr]
      induction i with
      | zero => exact root
      | succ i ih =>
        change X (a i ++ [X (a i ++ [true]) 0]) 0 = true
        cases e : X (a i ++ [true]) 0 with
        | true => exact e
        | false =>
          exact (step _ ih).resolve_right (by simp [e])
    refine ⟨δ,fun u => ⟨fun h => ⟨u.length,?_⟩,?_⟩⟩
    · rcases chain u _ h (active u.length) with le | ge
      · exact le.eq_of_length (by simp)
      · exact (ge.eq_of_length (by simp)).symm
    · rintro ⟨i,rfl⟩
      exact active i
  · rintro ⟨δ,h⟩
    refine ⟨(h []).mpr ⟨0,rfl⟩,fun u hu => ?_,fun u v hu hv => ?_⟩
    · obtain ⟨i,rfl⟩ := (h u).mp hu
      have next := (h _).mpr ⟨i+1,(Odd.pref_succ δ i).symm⟩
      cases e : δ i <;> rw [e] at next
      · exact .inl next
      · exact .inr next
    · obtain ⟨i,rfl⟩ := (h u).mp hu
      obtain ⟨j,rfl⟩ := (h v).mp hv
      rcases Nat.le_total i j with le | ge
      · exact .inl (Prefix.Interval.pref_prefix δ le)
      · exact .inr (Prefix.Interval.pref_prefix δ ge)

variable (ls : Listing A) (pr : A → Nat) (test : ∀ {n}, Fin n → A → FO V n)

private def priorityTest (f : Nat → Bool) : FO (V ⊕ Fin 1) 2 :=
  FO.some ls.elems (fun x => .conj ((test 0 x).rename .inl) (truth (f (pr x))))

private def evenOnBranch : FO (V ⊕ Fin 1) 0 :=
  FO.some ls.elems (fun x => .conj (truth (decide (pr x % 2 = 0))) (.conj
    (FO.all ((chosen 0).implies (.ex (.conj (chosen 0)
      (.conj (.ancestor 1 0) (priorityTest ls pr test (fun p => decide (p = pr x))))))))
    (.ex (.conj (chosen 0) (FO.all ((chosen 0).implies
      ((FO.ancestor 1 0).implies (priorityTest ls pr test (fun p => decide (p ≤ pr x))))))))))

/-- For every branch of the given tree, the greatest recurrent priority is even. -/
def parity : MSO V 0 :=
  .neg (Bind.close 1 (branch.conj (evenOnBranch ls pr test).neg).compile)

variable (s : Addr → V → Bool) (ρ : Addr → A)
  (good : ∀ n (r : Fin n → Addr) i x, (test i x).eval s r ↔ ρ (r i) = x)

include good in
private theorem priorityTest_iff (X : Addr → Fin 1 → Bool) (f : Nat → Bool) (u : Addr) (r : Fin 1 → Addr) :
    (priorityTest ls pr test f).eval (fun u => Sum.elim (s u) (X u)) (Fin.cases u r) ↔
      f (pr (ρ u)) = true := by
  simp [priorityTest,FO.eval,ls.covers,FO.rename_iff,good]

private theorem allAlong {X : Addr → Fin 1 → Bool} {δ : Word.Ray}
    (h : ∀ u, X u 0 = true ↔ ∃ i, u = pref δ i) (P : Addr → Prop) :
    (∀ u, X u 0 = true → P u) ↔ ∀ i, P (pref δ i) := by
  simp [h]

private theorem someAlong {X : Addr → Fin 1 → Bool} {δ : Word.Ray}
    (h : ∀ u, X u 0 = true ↔ ∃ i, u = pref δ i) (P : Addr → Prop) :
    (∃ u, X u 0 = true ∧ P u) ↔ ∃ i, P (pref δ i) := by
  constructor
  · rintro ⟨u,hu,p⟩
    obtain ⟨i,rfl⟩ := (h u).mp hu
    exact ⟨i,p⟩
  · rintro ⟨i,p⟩
    exact ⟨_,(h _).mpr ⟨i,rfl⟩,p⟩

include good in
private theorem evenOnBranch_iff (X : Addr → Fin 1 → Bool) (δ : Word.Ray)
    (h : ∀ u, X u 0 = true ↔ ∃ i, u = pref δ i) :
    (evenOnBranch ls pr test).eval (fun u => Sum.elim (s u) (X u)) Fin.elim0 ↔
      MaxEven (fun i => pr (ρ (pref δ i))) := by
  have one (u r : Addr) : Fin.cases r (fun i => Fin.cases u Fin.elim0 i) (1 : Fin 2) = u := rfl
  have le (i j : Nat) : pref δ i <+: pref δ j ↔ i ≤ j :=
    ⟨fun p => by simpa using p.length_le, Prefix.Interval.pref_prefix δ⟩
  simp [evenOnBranch,chosen,FO.eval,ls.covers,priorityTest_iff ls pr test s ρ good X,
    one,allAlong h,someAlong h,le]
  constructor
  · rintro ⟨x,ev,inf,bd⟩
    exact ⟨pr x,ev,inf,bd⟩
  · rintro ⟨e,ev,inf,bd⟩
    obtain ⟨i,_,hit⟩ := inf 0
    subst e
    exact ⟨ρ (pref δ i),ev,inf,bd⟩

include good in
theorem parity_iff :
    (parity ls pr test).eval (Formula.env ∘ s) ↔
      ∀ δ : Word.Ray, MaxEven (fun i => pr (ρ (Odd.pref δ i))) := by
  rw [parity,MSO.eval,Bind.close_iff]
  simp only [closedFO_iff,FO.eval,not_exists,not_and,Classical.not_not,branch_iff]
  constructor
  · intro valid δ
    let X (u : Addr) (_ : Fin 1) := decide (u = pref δ u.length)
    have h (u : Addr) : X u 0 = true ↔ ∃ i, u = pref δ i := by
      simp only [X,decide_eq_true_eq]
      exact ⟨fun eq => ⟨_,eq⟩,by rintro ⟨i,rfl⟩; simp⟩
    exact (evenOnBranch_iff ls pr test s ρ good X δ h).mp (valid X ⟨δ,h⟩)
  · rintro valid X ⟨δ,h⟩
    exact (evenOnBranch_iff ls pr test s ρ good X δ h).mpr (valid δ)

end Cost.Sep
