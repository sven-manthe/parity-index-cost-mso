import Cost.DomainCell

/-! Unguarded repetition at a stop would invalidate the mixed case.
The recursion ends there with fixed accepting pieces. -/
namespace Index.Domain.Lower
open Factor Challenge
open Factor.Odd (pref pref_succ)
variable {l : Nat} {P : Aut l} {q : P.Q}

abbrev Family (P : Aut l) := Addr → Piece P

theorem fixed {X : Type} {op : (Addr → Addr → X) → Addr → Addr → X} (t : Addr → X)
    (guarded : ∀ n f g, (∀ a, Same n (f a) (g a)) → ∀ a, Same (n+1) (op f a) (op g a)) :
    ∃ g, ∀ a, g a = op g a := by
  let iter : Nat → Addr → Addr → X := Nat.rec (fun _ => t) (fun _ x => op x)
  have agree (n m : Nat) (h : n ≤ m) : ∀ a, Same n (iter m a) (iter n a) := by
    induction n generalizing m with
    | zero => intro a u hu; omega
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m => exact guarded n _ _ (ih _ (by omega))
  let g : Addr → Addr → X := fun a v => iter (v.length+1) a v
  have limit (n) : ∀ a, Same n (g a) (iter n a) := by
    intro a u hu
    exact (agree (u.length+1) n hu a u (Nat.lt_succ_self _)).symm
  refine ⟨g,fun a => ?_⟩
  funext u
  exact (guarded u.length _ _ (limit _) a u (Nat.lt_succ_self _)).symm

def kids (k : Piece P) (p : Paint) (g : Family P) (a : Addr) (d : Bool) :=
  if p a = 0 then k else g (a++[d])

structure Code (C : Split P q) (p : Paint) (tag : Nat → Piece P) where
  ok : ∀ i, Done P q (tag i)
  g : Family P
  eq : ∀ a, g a = C.cell (tag (p a)) (kids (tag 0) p g a)

namespace Split
variable (C : Split P q)
theorem assemble (p : Paint) {tag : Nat → Piece P} (ok : ∀ i, Done P q (tag i)) :
    Nonempty (Code C p tag) := by
  let op := fun (g : Family P) a => C.cell (tag (p a)) (kids (tag 0) p g a)
  obtain ⟨g,hg⟩ := fixed (op := op) (tag 0) (by
    intro n f g h a
    apply C.cell_same
    intro d
    unfold kids
    split
    · exact Same.ident _ _
    · exact h _)
  exact ⟨⟨ok,g,hg⟩⟩
end Split

namespace Code
variable {C : Split P q} {p : Paint} {tag : Nat → Piece P} (E : Code C p tag)

theorem root (a) : Above P q (E.g a) := by rw [E.eq a]; rfl

theorem safe (n) (a) : Safe P (E.g a) n := by
  induction n generalizing a with
  | zero => intro u hu; omega
  | succ n ih =>
    rw [E.eq a]
    apply C.cell_safe (E.ok _)
    · intro d; unfold kids; split
      · exact (E.ok _).1
      · exact E.root _
    · intro d; unfold kids; split
      · exact (E.ok _).2.1 _
      · exact ih _

theorem stop {a} (h : p a = 0) : Done P q (E.g a) := by
  rw [E.eq]
  simp only [Split.cell,kids,h,ite_true]
  exact C.pair_done (C.pair_done (E.ok _) (E.ok _)) (E.ok _)

theorem enter {a} (live : Live p a) :
    below (E.g []) ((C.route []).atNode a) = E.g a := by
  induction live with
  | root => rfl
  | @next u d _ nz ih =>
    rw [Route.child,below_append,ih,E.eq u,C.read,kids,ite_eq_right nz]

theorem display {a} (live : Live p a) :
    below (E.g []) ((C.route []).atNode a ++ C.marker) = tag (p a) := by
  rw [below_append,E.enter live,E.eq a,C.symbol]

theorem high {a} (live : Live p a) (d) :
    OnPath (pr P (E.g [])) ((C.route []).atNode a) ((C.route []).path d) (C.peak d) := by
  have h := sweep_peak (pr P (below (E.g []) ((C.route []).atNode a))) ((C.route []).path d)
    (by simp [Route.path])
  rw [show sweep (pr P (below (E.g []) ((C.route []).atNode a))) ((C.route []).path d) =
    C.peak d by rw [E.enter live,E.eq a,C.cell_high]] at h
  exact h

end Code
end Index.Domain.Lower
