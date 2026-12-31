import Cost.DomainImageLocal

/-! Decorate a given expansion by a run of the forward-image machine.
The root state of every recursive call is fixed from the start. Each
application of a frame therefore determines one further level of the
decoration, even when both arms and the common stem are empty. -/
namespace Index.Domain.Encoding.Image
open Factor
variable {l k n : Nat} {M : Map k l} {s : InputTree k}

private def Agree (h : Nat) (p q : Piece l n) :=
  root p = root q ∧ ∀ u : Addr, u.length < h → p u = q u

private theorem ident (h) (p : Piece l n) : Agree h p p :=
  ⟨rfl,fun _ _ => rfl⟩

private theorem pair_agree {h} {p q r t : Piece l n} (a : Fin l)
    (left : Agree h p q) (right : Agree h r t) :
    Agree (h+1) (pair a p r) (pair a q t) := by
  have eq : pair a p r [] = pair a q t [] := by simp only [pair,graft,left.1,right.1]
  refine ⟨congrArg Prod.snd eq,?_⟩
  rintro (_|⟨_|_,u⟩) lt
  · exact eq
  · exact left.2 u (Nat.lt_of_succ_lt_succ lt)
  · exact right.2 u (Nat.lt_of_succ_lt_succ lt)

private theorem wrap_agree {h} {p q : Piece l n} (s : Stem l)
    (e : Agree h p q) : Agree h (wrap s p) (wrap s q) := by
  induction s with
  | nil => exact e
  | cons L s ih =>
    rw [wrap,wrap]
    have cut {x y : Piece l n} (a : Agree (h+1) x y) : Agree h x y :=
      ⟨a.1,fun u lt => a.2 u (by omega)⟩
    split
    · exact cut (pair_agree _ (ident _ _) ih)
    · exact cut (pair_agree _ ih (ident _ _))

private theorem expand_agree {h} {p q : Bool → Piece l n} (a : Fin k) (v : Fin n)
    (e : ∀ d, Agree h (p d) (q d)) :
    Agree (h+1) (expand M v a p) (expand M v a q) := by
  have change {x y : Piece l n} (eq : Agree (h+1) x y) :
      Agree (h+1) (changeRoot (.call v) x) (changeRoot (.call v) y) := by
    refine ⟨rfl,?_⟩
    rintro (_|⟨d,u⟩) lt
    · rw [changeRoot,changeRoot,eq.2 [] lt]
    · exact eq.2 _ lt
  unfold expand
  apply change
  cases stop M a
  · exact wrap_agree _ (pair_agree _ (wrap_agree _ (e _)) (wrap_agree _ (e _)))
  · exact ident _ _

theorem build (ρ : Addr → Fin n) {t : InputTree l} (h : M.Expands s t) :
    ∃ r, Aligned M s ρ r ∧ tree (wrap M.access (r [])) = t := by
  obtain ⟨_,g,rfl,out⟩ := h
  let op (r : Family l n) (u : Addr) := expand M (ρ u) (s u) (fun d => r (u++[d]))
  let init : Family l n := fun u a => (g u a,.call (ρ u))
  let iter : Nat → Family l n := Nat.rec init fun _ r => op r
  have label (i) (u) : tree (iter i u) = g u := by
    induction i generalizing u with
    | zero => rfl
    | succ i ih =>
      change tree (expand M (ρ u) (s u) (fun d => iter i (u++[d]))) = _
      rw [tree_expand]
      simp only [ih]
      exact (out u).symm
  have state (i u) : root (iter i u) = .call (ρ u) := by cases i <;> rfl
  have stable (i j) (le : i ≤ j) (u) : Agree i (iter j u) (iter i u) := by
    induction i generalizing j u with
    | zero => exact ⟨(state j u).trans (state 0 u).symm,fun _ lt => by omega⟩
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        exact expand_agree (p := fun d => iter j (u++[d])) (q := fun d => iter i (u++[d]))
          (M := M) (s u) (ρ u) (fun _ => ih _ (by omega) _)
  let r : Family l n := fun u a => iter (a.length+1) u a
  have approx (i u) : Agree i (r u) (iter i u) := by
    refine ⟨(state 1 u).trans (state i u).symm,?_⟩
    exact fun a lt => ((stable _ _ lt u).2 a (Nat.lt_succ_self _)).symm
  refine ⟨r,?_,?_⟩
  · intro u
    funext a
    exact ((expand_agree (p := fun d => r (u++[d])) (q := fun d => iter a.length (u++[d]))
      (M := M) (s u) (ρ u) (fun _ => approx a.length _)).2 a (Nat.lt_succ_self _)).symm
  · have eq : tree (r []) = g [] := funext fun a => congrFun (label (a.length+1) []) a
    rw [tree_wrap,eq]

end Index.Domain.Encoding.Image
