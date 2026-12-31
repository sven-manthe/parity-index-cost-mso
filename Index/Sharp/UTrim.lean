import Index.Sharp.UFacts

/-! A checked emission preserves a cheap run. Select the starts of the
matching returns, omitting only the first start. The next return to p
may have a different product, but a product between chosen starts
is always x. -/
namespace Index.Sharp.Block
variable {X : Type} {A : Alg X} {r : Nat} (B : Block A r) {p x : A.M}

theorem trim {s : Nat → X} {K : Nat} {C : Cheap A s K}
    (hc : B.Covered C) (hx : A.sharp x ≠ x)
    (ret : Returns B.prod B.n p x) (big : K < B.cnt (B.n-1) p x) :
    C.has (B.cut 0) (B.cut B.n) (A.mul p (A.sharp x)) := by
  have ⟨_,_,lt,_,last,_⟩ := ret
  have pos : 0 < B.n := by omega
  have step := (B.step (B.n-1) (by omega) p x hx).1
  rw [Nat.sub_add_cancel pos] at step
  have count := step ret
  have find (m : Fin (K+1)) :
      ∃ i, B.Start p x i ∧ B.cnt i p x = m.val+1 ∧ i < B.n :=
    B.start_of_count hx (Nat.le_refl _) (by omega)
  obtain ⟨f,spec⟩ := Classical.axiomOfChoice find
  obtain ⟨a,b,ab,eq⟩ := finite_collision (fun m => C.color (B.cut (f m)))
  obtain ⟨i,si,ci,ilt⟩ := B.start_of_count (p := p) hx (Nat.le_refl _)
    (m := 0) (by omega)
  obtain ⟨sa,ca,alt⟩ := spec a
  obtain ⟨sb,cb,blt⟩ := spec b
  have ia : i < f a := by
    apply Nat.lt_of_not_ge
    intro le
    have := B.cnt_le (p := p) hx le (by omega)
    omega
  have fb : f a < f b := by
    apply Nat.lt_of_not_ge
    intro le
    have := B.cnt_le (p := p) hx le (by omega)
    omega
  have first := B.cover hc (Nat.zero_le i) (Nat.le_of_lt ilt)
  rw [si.2.1] at first
  have piece {j l : Nat} (sj : B.Start p x j) (jl : j < l) (ln : l ≤ B.n)
      (pl : B.prod 0 l = p) : C.has (B.cut j) (B.cut l) x := by
    rw [← B.start_prod sj jl ln pl]
    exact B.cover hc (Nat.le_of_lt jl) ln
  have sharp := C.trim (B.lt ia (by omega)) (B.lt fb (by omega))
    (B.lt blt (Nat.le_refl _)) (piece si ia (by omega) sa.2.1)
    (piece sa fb (by omega) sb.2.1) (piece sb blt (Nat.le_refl _) last) eq
  exact C.join (B.le (Nat.zero_le _) (by omega))
    (B.le (Nat.le_of_lt ilt) (Nat.le_refl _)) first sharp

end Index.Sharp.Block
