import Index.Sharp.Unit

/-! Local order, products and counter facts for pending blocks. -/
namespace Index.Sharp
variable {X : Type}

theorem uniformBound_ge (A : Alg X) (k h : Nat) : h ≤ uniformBound A k h :=
  spanBound_ge ..

namespace Block
variable {A : Alg X} {r : Nat} (B : Block A r) {i j l : Nat} {p x : A.M}

theorem le (ij : i ≤ j) (jn : j ≤ B.n) : B.cut i ≤ B.cut j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with rfl|lt
    · exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (B.inc j jn))

theorem lt (ij : i < j) (jn : j ≤ B.n) : B.cut i < B.cut j :=
  Nat.lt_of_lt_of_le (B.inc i (by omega)) (B.le ij jn)

theorem cover {s : Nat → X} {K : Nat} {C : Cheap A s K}
    (hc : B.Covered C) (ij : i ≤ j) (jn : j ≤ B.n) :
    C.has (B.cut i) (B.cut j) (B.prod i j) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [B.unit _ jn]
    exact C.empty _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with rfl|lt
    · rw [B.unit _ jn]
      exact C.empty _
    rw [← B.mul (show i ≤ j from by omega) (Nat.le_succ j) jn]
    exact C.join (B.le (by omega) (by omega)) (Nat.le_of_lt (B.inc j jn))
      (ih (by omega) (by omega)) (hc j jn)

/-- At i a nonempty prefix of value p is followed by a first return of value x. -/
def Start (p x : A.M) (i : Nat) : Prop :=
  0 < i ∧ B.prod 0 i = p ∧ ∃ j, i < j ∧ j ≤ B.n ∧ B.prod 0 j = p ∧ B.prod i j = x ∧
    ∀ l, i < l → l < j → B.prod 0 l ≠ p

theorem cnt_le (hx : A.sharp x ≠ x) (ij : i ≤ j) (jn : j ≤ B.n) :
    B.cnt i p x ≤ B.cnt j p x := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with rfl|lt
    · exact Nat.le_refl _
    have prev := ih (by omega) (by omega)
    obtain ⟨hit,miss⟩ := B.step j jn p x hx
    by_cases ret : Returns B.prod (j+1) p x
    · rw [hit ret]; omega
    · rw [miss ret]; exact prev

theorem cnt_same (hx : A.sharp x ≠ x) (ij : i ≤ j) (jn : j ≤ B.n)
    (none : ∀ l, i < l → l ≤ j → B.prod 0 l ≠ p) :
    B.cnt i p x = B.cnt j p x := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with rfl|lt
    · rfl
    have nonret : ¬Returns B.prod (j+1) p x := by
      rintro ⟨_,_,_,_,pj,_⟩
      exact none _ lt (Nat.le_refl _) pj
    rw [(B.step j jn p x hx).2 nonret]
    exact ih (by omega) (by omega) fun l il lj => none l il (by omega)

theorem cnt_lt (hx : A.sharp x ≠ x) (si : B.Start p x i)
    (ij : i < j) (jn : j ≤ B.n) (pj : B.prod 0 j = p) :
    B.cnt i p x < B.cnt j p x := by
  obtain ⟨zi,pi,l,il,ln,pl,xl,no⟩ := si
  have lj : l ≤ j := Nat.le_of_not_gt fun jl => no _ ij jl pj
  cases l with
  | zero => omega
  | succ l =>
    have inc := (B.step l ln p x hx).1 ⟨i,zi,il,pi,pl,xl,no⟩
    have := B.cnt_le (p := p) hx (show i ≤ l from by omega) (by omega)
    have := B.cnt_le (p := p) hx lj jn
    omega

theorem start_of_count (hx : A.sharp x ≠ x) (jn : j ≤ B.n)
    {m : Nat} (low : m < B.cnt j p x) :
    ∃ i, B.Start p x i ∧ B.cnt i p x = m ∧ i < j := by
  induction j with
  | zero =>
    rw [B.zero] at low
    omega
  | succ j ih =>
    by_cases old : m < B.cnt j p x
    · obtain ⟨i,si,eq,ij⟩ := ih (by omega) old
      exact ⟨i,si,eq,by omega⟩
    obtain ⟨hit,miss⟩ := B.step j jn p x hx
    by_cases ret : Returns B.prod (j+1) p x
    · have h := hit ret
      obtain ⟨i,zi,ij,pi,pj,ix,no⟩ := ret
      have count := B.cnt_same (p := p) hx (show i ≤ j from by omega)
        (by omega) (fun l il lj => no l il (by omega))
      exact ⟨i,⟨zi,pi,j+1,ij,jn,pj,ix,no⟩,by omega,ij⟩
    · have := miss ret
      omega

end Block
end Index.Sharp
