import Index.Sharp.Unit
import Index.Sharp.Control

/-! Maintenance of a pending block. Purely semantic extensions store
absolute cuts and all past counts. The table of last-return products
is the only extra block information required in finite control. -/
namespace Index.Sharp
variable {X : Type} {A : Alg X} {r : Nat}

theorem Returns.congr {u v : Nat → Nat → A.M} {j : Nat} {p x : A.M}
    (h : ∀ {a b}, a ≤ b → b ≤ j → u a b = v a b) :
    Returns (A := A) u j p x ↔ Returns (A := A) v j p x := by
  unfold Returns
  apply exists_congr
  intro i
  by_cases ij : i < j
  · rw [h (Nat.zero_le i) (Nat.le_of_lt ij), h (Nat.zero_le j) (Nat.le_refl j),
        h (Nat.le_of_lt ij) (Nat.le_refl j)]
    have last : (∀ l, i < l → l < j → u 0 l ≠ p) ↔ (∀ l, i < l → l < j → v 0 l ≠ p) := by
      constructor
      · intro a l il lj
        rw [← h (Nat.zero_le l) (Nat.le_of_lt lj)]
        exact a l il lj
      · intro a l il lj
        rw [h (Nat.zero_le l) (Nat.le_of_lt lj)]
        exact a l il lj
    rw [last]
  · simp [ij]

namespace Block

structure Prefix (B D : Block A r) : Prop where
  le : B.n ≤ D.n
  cut : ∀ {i}, i ≤ B.n → B.cut i = D.cut i
  prod : ∀ {i j}, i ≤ j → j ≤ B.n → B.prod i j = D.prod i j
  cnt : ∀ {i}, i ≤ B.n → B.cnt i = D.cnt i

theorem Prefix.refl (B : Block A r) : B.Prefix B :=
  ⟨Nat.le_refl _, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Prefix.trans {B D E : Block A r} (h : B.Prefix D) (g : D.Prefix E) :
    B.Prefix E where
  le := Nat.le_trans h.le g.le
  cut hi := (h.cut hi).trans (g.cut (Nat.le_trans hi h.le))
  prod ij hj := (h.prod ij hj).trans (g.prod ij (Nat.le_trans hj h.le))
  cnt hi := (h.cnt hi).trans (g.cnt (Nat.le_trans hi h.le))

theorem Prefix.returns {B D : Block A r} (h : B.Prefix D) {j : Nat} (hj : j ≤ B.n)
    {p x : A.M} : Returns (A := A) B.prod j p x ↔ Returns (A := A) D.prod j p x :=
  Returns.congr (fun ij bj => h.prod ij (Nat.le_trans bj hj))

def nil (A : Alg X) (r i : Nat) : Block A r where
  n := 0
  cut := fun _ => i
  prod := fun _ _ => A.one
  cnt := fun _ _ _ => 0
  inc _ h := by omega
  unit _ _ := rfl
  mul _ _ _ := A.left _
  token _ h := by omega
  color _ h := by omega
  zero _ _ := rfl
  step _ h := by omega

@[simp] theorem nil_n (A : Alg X) (r i : Nat) : (nil A r i).n = 0 := rfl
@[simp] theorem nil_cut (A : Alg X) (r i j : Nat) : (nil A r i).cut j = i := rfl
@[simp] theorem nil_prod (A : Alg X) (r i a b : Nat) : (nil A r i).prod a b = A.one := rfl
@[simp] theorem nil_cnt (A : Alg X) (r i j : Nat) (p x : A.M) :
    (nil A r i).cnt j p x = 0 := rfl

variable (B : Block A r)

private def extendProd (y : A.M) (a b : Nat) : A.M :=
  if b ≤ B.n then B.prod a b
  else if a ≤ B.n then A.mul (B.prod a B.n) y else A.one

open scoped Classical in
private noncomputable def extendCnt (y : A.M) (i : Nat) (p x : A.M) : Nat :=
  if i ≤ B.n then B.cnt i p x
  else if Returns (A := A) (B.extendProd y) i p x ∧ A.sharp x ≠ x
       then B.cnt B.n p x + 1 else B.cnt B.n p x

noncomputable def push (j : Nat) (y : A.M) (lt : B.cut B.n < j)
    (le : A.rank y ≤ r) (eq : A.rank (A.mul (B.prod 0 B.n) y) = r) : Block A r where
  n := B.n + 1
  cut i := if i ≤ B.n then B.cut i else j
  prod := B.extendProd y
  cnt := B.extendCnt y
  inc i hi := by
    by_cases h : i < B.n
    · simpa only [ite_eq_left (show i ≤ B.n by omega), ite_eq_left (show i + 1 ≤ B.n by omega)]
        using B.inc i h
    · obtain rfl : i = B.n := by omega
      simpa [Nat.not_succ_le_self] using lt
  unit i hi := by
    by_cases h : i ≤ B.n
    · simp [extendProd, h, B.unit i h]
    · simp [extendProd, h]
  mul := by
    intro a b c ab bc hc
    by_cases cc : c ≤ B.n
    · simp only [extendProd, ite_eq_left cc, ite_eq_left (Nat.le_trans bc cc), B.mul ab bc cc]
    by_cases bb : b ≤ B.n
    · simp only [extendProd, ite_eq_left bb, ite_eq_right cc, ite_eq_left (Nat.le_trans ab bb)]
      rw [← A.assoc, B.mul ab bb (Nat.le_refl _)]
    simp [extendProd, cc, bb, A.right]
  token i hi := by
    by_cases h : i < B.n
    · simpa only [extendProd, ite_eq_left (show i+1 ≤ B.n by omega)] using B.token i h
    obtain rfl : i = B.n := by omega
    simpa [extendProd, Nat.not_succ_le_self, B.unit B.n (Nat.le_refl _), A.left] using le
  color i hi := by
    by_cases h : i < B.n
    · simpa only [extendProd, ite_eq_left (show i+1 ≤ B.n by omega)] using B.color i h
    obtain rfl : i = B.n := by omega
    simpa [extendProd, Nat.not_succ_le_self] using eq
  zero p x := by simp [extendCnt, B.zero]
  step := by
    intro i hi p x ux
    by_cases old : i < B.n
    · have h : Returns (A := A) B.prod (i+1) p x ↔
          Returns (A := A) (B.extendProd y) (i+1) p x := by
        apply Returns.congr
        intro a b _ hb
        simp [extendProd, show b ≤ B.n by omega]
      rw [← h]
      simpa only [extendCnt, ite_eq_left (show i+1 ≤ B.n by omega), ite_eq_left (show i ≤ B.n by omega)]
        using B.step i old p x ux
    obtain rfl : i = B.n := by omega
    constructor <;> intro h <;> simp [extendCnt, h, ux, Nat.not_succ_le_self]

section
variable (j : Nat) (y : A.M) (lt : B.cut B.n < j)
    (le : A.rank y ≤ r) (eq : A.rank (A.mul (B.prod 0 B.n) y) = r)

@[simp] theorem push_n : (B.push j y lt le eq).n = B.n + 1 := rfl

theorem push_prefix : B.Prefix (B.push j y lt le eq) where
  le := Nat.le_succ _
  cut := by intro i hi; simp [push, hi]
  prod := by intro i l _ hl; simp [push, extendProd, hl]
  cnt := by intro i hi; funext p x; simp [push, extendCnt, hi]

@[simp] theorem push_cut : (B.push j y lt le eq).cut (B.n+1) = j := by
  simp [push, Nat.not_succ_le_self]

theorem push_prod {i : Nat} (hi : i ≤ B.n) :
    (B.push j y lt le eq).prod i (B.n+1) = A.mul (B.prod i B.n) y := by
  simp [push, extendProd, Nat.not_succ_le_self, hi]

@[simp] theorem push_token : (B.push j y lt le eq).prod B.n (B.n+1) = y := by
  rw [B.push_prod j y lt le eq (Nat.le_refl _), B.unit B.n (Nat.le_refl _), A.left]

@[simp] theorem push_full :
    (B.push j y lt le eq).prod 0 (B.n+1) = A.mul (B.prod 0 B.n) y :=
  B.push_prod j y lt le eq (Nat.zero_le _)

end

def Last (p : A.M) (i : Nat) : Prop :=
  0 < i ∧ i ≤ B.n ∧ B.prod 0 i = p ∧ ∀ l, i < l → l ≤ B.n → B.prod 0 l ≠ p

open scoped Classical in
noncomputable def mem (p : A.M) : Option A.M :=
  if h : ∃ i, B.Last p i then some (B.prod h.choose B.n) else none

theorem Last.unique {B : Block A r} {p : A.M} {i j : Nat}
    (hi : B.Last p i) (hj : B.Last p j) : i = j := by
  rcases Nat.lt_trichotomy i j with ij|ij|ji
  · exact False.elim (hi.2.2.2 j ij hj.2.1 hj.2.2.1)
  · exact ij
  · exact False.elim (hj.2.2.2 i ji hi.2.1 hi.2.2.1)

theorem mem_some {p z : A.M} :
    B.mem p = some z ↔ ∃ i, B.Last p i ∧ B.prod i B.n = z := by
  unfold mem
  split
  next h =>
    simp only [Option.some.injEq]
    constructor
    · exact fun hz => ⟨_, h.choose_spec, hz⟩
    · rintro ⟨i, hi, hprod⟩
      rw [h.choose_spec.unique hi]
      exact hprod
  next h =>
    exact ⟨fun no => (nomatch no), fun ⟨i,hi,_⟩ => False.elim (h ⟨i,hi⟩)⟩

@[simp] theorem nil_mem (A : Alg X) (r i : Nat) (p : A.M) : (nil A r i).mem p = none := by
  have empty : ¬∃ j, (nil A r i).Last p j := by
    rintro ⟨j,hj,hj',_⟩
    rw [nil_n] at hj'
    omega
  simp [mem, empty]

section
variable (j : Nat) (y : A.M) (lt : B.cut B.n < j)
    (le : A.rank y ≤ r) (eq : A.rank (A.mul (B.prod 0 B.n) y) = r)

theorem push_returns {p x : A.M} :
    Returns (A := A) (B.push j y lt le eq).prod (B.n+1) p x ↔
      p = A.mul (B.prod 0 B.n) y ∧ (B.mem p).map (fun z => A.mul z y) = some x := by
  have pre := B.push_prefix j y lt le eq
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, pos, hi, beg, fin, span, last⟩
    have ib : i ≤ B.n := by omega
    rw [push_full] at fin
    rw [push_prod _ _ _ _ _ _ ib] at span
    refine ⟨fin.symm, _, (B.mem_some).mpr ⟨i, ⟨pos, ib, (pre.prod (Nat.zero_le _) ib).trans beg, ?_⟩, rfl⟩, span⟩
    intro l il hl
    rw [pre.prod (Nat.zero_le l) hl]
    exact last l il (by omega)
  · rintro ⟨rfl,z,hz,rfl⟩
    obtain ⟨i,⟨pos,ib,beg,last⟩,rfl⟩ := B.mem_some.mp hz
    refine ⟨i, pos, by omega, ?_, B.push_full _ _ _ _ _, B.push_prod _ _ _ _ _ ib, ?_⟩
    · rw [← pre.prod (Nat.zero_le _) ib, beg]
    · intro l il hl
      rw [← pre.prod (Nat.zero_le l) (by omega)]
      exact last l il (by omega)

theorem push_cnt (p x : A.M) :
    (B.push j y lt le eq).cnt (B.n+1) p x =
    if A.sharp x ≠ x ∧ p = A.mul (B.prod 0 B.n) y ∧
        (B.mem p).map (fun z => A.mul z y) = some x
    then B.cnt B.n p x + 1 else B.cnt B.n p x := by
  have ret := B.push_returns j y lt le eq (p := p) (x := x)
  split
  next h =>
    have hit := ret.mpr h.2
    change Returns (A := A) (B.extendProd y) (B.n+1) p x at hit
    simp [push, extendCnt, Nat.not_succ_le_self, hit, h.1]
  next h =>
    have miss : ¬ (Returns (A := A) (B.extendProd y) (B.n+1) p x ∧ A.sharp x ≠ x) :=
      fun g => h ⟨g.2, ret.mp g.1⟩
    simp only [push, extendCnt, ite_eq_right (Nat.not_succ_le_self _), ite_eq_right miss]

theorem push_mem (p : A.M) :
    (B.push j y lt le eq).mem p =
    if p = A.mul (B.prod 0 B.n) y then some A.one else
      (B.mem p).map (fun z => A.mul z y) := by
  have pre := B.push_prefix j y lt le eq
  split
  next h =>
    apply (mem_some _).mpr
    refine ⟨B.n+1, ⟨by omega, Nat.le_refl _, ?_, ?_⟩, (B.push j y lt le eq).unit _ (Nat.le_refl _)⟩
    · rw [push_full, h]
    · intro l il hl
      rw [push_n] at hl
      omega
  next h =>
    apply Option.ext
    intro z
    rw [mem_some, Option.map_eq_some_iff]
    constructor
    · rintro ⟨i, ⟨pos, hi, beg, last⟩, rfl⟩
      rw [push_n] at hi
      have ib : i ≤ B.n := by
        apply Classical.byContradiction; intro no
        have eqi : i = B.n+1 := by omega
        rw [eqi,push_full] at beg
        exact h beg.symm
      refine ⟨_, (B.mem_some).mpr ⟨i, ⟨pos, ib, (pre.prod (Nat.zero_le _) ib).trans beg, ?_⟩, rfl⟩, ?_⟩
      · intro l il hl
        rw [pre.prod (Nat.zero_le _) hl]
        exact last l il (by rw [push_n]; omega)
      · rw [push_n, B.push_prod _ _ _ _ _ ib]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i,⟨pos,ib,beg,last⟩,rfl⟩ := B.mem_some.mp hw
      refine ⟨i, ⟨pos, Nat.le_trans ib pre.le, ?_, ?_⟩, B.push_prod _ _ _ _ _ ib⟩
      · rw [← pre.prod (Nat.zero_le _) ib, beg]
      · intro l il hl
        rw [push_n] at hl
        by_cases lb : l ≤ B.n
        · rw [← pre.prod (Nat.zero_le _) lb]
          exact last l il lb
        · rw [show l = B.n+1 by omega, push_full]
          exact Ne.symm h

end
end Block
end Index.Sharp
