import Index.Sharp.RankFacts
import Index.Sharp.UBase

/-! Products of consecutive returns and their ranks. -/
namespace Index.Sharp

/-- Two indices have the same color. -/
theorem finite_collision {K : Nat} (f : Fin (K+1) → Fin K) :
    ∃ i j, i.val < j.val ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have nd : (List.ofFn f).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact fun eq => no ⟨_,_,lt,eq⟩
  have := Alg.nodup_length (ys := List.finRange K) nd
    (fun {_} _ => List.mem_finRange _)
  simp at this
  omega

namespace Block
variable {X : Type} {A : Alg X} {r : Nat} (B : Block A r) {i j l : Nat} {p x : A.M}

theorem rank_interval (ij : i < j) (jn : j ≤ B.n) : A.rank (B.prod i j) = r := by
  have upper := A.rank_mul_left (B.prod i (i+1)) (B.prod (i+1) j)
  rw [B.mul (Nat.le_succ i) ij jn] at upper
  have lower := A.rank_mul_right (B.prod 0 i) (B.prod i j)
  rw [B.mul (Nat.zero_le i) (Nat.le_of_lt ij) jn] at lower
  have col : A.rank (B.prod 0 j) = r := by
    cases j with
    | zero => omega
    | succ j => exact B.color j jn
  have tok := B.token i (by omega)
  omega

theorem fix (ij : i ≤ j) (jn : j ≤ B.n) (pi : B.prod 0 i = p) (pj : B.prod 0 j = p) :
    A.mul p (B.prod i j) = p := by
  rw [← pi,B.mul (Nat.zero_le i) ij jn,pj,pi]

theorem extend (hi : 0 < i) (ij : i < j) (jl : j ≤ l) (ln : l ≤ B.n)
    (pi : B.prod 0 i = p) (pj : B.prod 0 j = p) (pl : B.prod 0 l = p) :
    B.prod i l = B.prod i j := by
  rw [← B.mul (Nat.le_of_lt ij) jl ln]
  apply A.absorb (p := p) _ (B.fix (Nat.le_of_lt ij) (by omega) pi pj) (B.fix jl ln pj pl)
  rw [← pi,B.rank_interval hi (by omega),B.rank_interval ij (by omega)]

theorem idem (hi : 0 < i) (ij : i < j) (jn : j ≤ B.n)
    (pi : B.prod 0 i = p) (pj : B.prod 0 j = p) :
    A.mul (B.prod i j) (B.prod i j) = B.prod i j := by
  have eq := B.fix (Nat.le_of_lt ij) jn pi pj
  apply A.absorb _ eq eq
  rw [← pi,B.rank_interval hi (by omega),B.rank_interval ij jn]

theorem start_prod (si : B.Start p x i) (ij : i < j) (jn : j ≤ B.n)
    (pj : B.prod 0 j = p) : B.prod i j = x := by
  obtain ⟨zi,pi,l,il,_,pl,xl,no⟩ := si
  have lj : l ≤ j := Nat.le_of_not_gt fun jl => no _ ij jl pj
  exact (B.extend zi il lj jn pi pl pj).trans xl

theorem start_idem (si : B.Start p x i) : A.mul x x = x := by
  obtain ⟨zi,pi,l,il,ln,pl,rfl,_⟩ := si
  exact B.idem zi il ln pi pl

end Block
end Index.Sharp
