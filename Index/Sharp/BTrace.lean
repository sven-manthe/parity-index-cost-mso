import Index.Sharp.BProfile

/-! A trace labels a half-open interval of a physical state assignment.
The priority and counter projections retain exact maxima, also at joins. -/
namespace Index.Sharp.B

variable {l : Nat} {T : WordTable l} {s : Nat → Fin l} {q : Nat → Q T}
variable {i j k : Nat} {v w : Lab T}

inductive Trace (T : WordTable l) (s : Nat → Fin l) (q : Nat → Q T) :
    Nat → Nat → Lab T → Prop
  | empty (i : Nat) : Trace T s q i i (zero T)
  | step {i : Nat} : T.legal (q i) (s i) (q (i+1)) →
      Trace T s q i (i+1) (edge T (q i) (s i) (q (i+1)))
  | join {i j k : Nat} {v w : Lab T} : Trace T s q i j v → Trace T s q j k w →
      Trace T s q i k (add v w)

theorem Trace.le (tr : Trace T s q i j v) : i ≤ j := by
  induction tr with
  | empty => exact Nat.le_refl _
  | step => exact Nat.le_succ _
  | join _ _ a b => exact Nat.le_trans a b

def Connects (q r : Nat → Q T) (i j : Nat) := ∀ n, i ≤ n → n ≤ j → q n = r n

theorem Trace.congr (tr : Trace T s q i j v) {r : Nat → Q T}
    (h : Connects q r i j) : Trace T s r i j v := by
  induction tr with
  | empty => exact .empty _
  | @step i e =>
    rw [h i (by omega) (by omega), h (i+1) (by omega) (by omega)] at *
    exact .step e
  | join a b ih jh =>
    have := a.le
    have := b.le
    exact .join (ih fun n h1 h2 => h n h1 (by omega))
      (jh fun n h1 h2 => h n (by omega) h2)

def pri (T : WordTable l) (s : Nat → Fin l) (q : Nat → Q T) (n : Nat) :=
  T.priority (q n) (s n) (q (n+1))

theorem Trace.legal (tr : Trace T s q i j v) :
    ∀ n, i ≤ n → n < j → T.legal (q n) (s n) (q (n+1)) := by
  induction tr with
  | empty => intros; omega
  | @step i h =>
    intro n a b
    rwa [show n=i by omega]
  | @join i j k _ _ _ _ a b =>
    intro n h g
    by_cases u : n < j
    · exact a n h u
    · exact b n (by omega) g

theorem Trace.le_max (tr : Trace T s q i j v) :
    ∀ n, i ≤ n → n < j → pri T s q n ≤ v.d.val := by
  induction tr with
  | empty => intros; omega
  | @step i h =>
    intro n a b
    rw [show n=i by omega]; exact Nat.le_refl _
  | @join i j k v w _ _ a b =>
    intro n h g
    change _ ≤ max v.d.val w.d.val
    by_cases u : n < j
    · exact Nat.le_trans (a n h u) (Nat.le_max_left ..)
    · exact Nat.le_trans (b n (by omega) g) (Nat.le_max_right ..)

theorem Trace.max_le (tr : Trace T s q i j v) {d : Nat}
    (h : ∀ n, i ≤ n → n < j → pri T s q n ≤ d) : v.d.val ≤ d := by
  induction tr with
  | empty => exact Nat.zero_le _
  | @step i _ => exact h i (by omega) (by omega)
  | @join i j k v w a b ih jh =>
    have := a.le
    have := b.le
    change max v.d.val w.d.val ≤ d
    exact Nat.max_le.mpr ⟨ih fun n l r => h n l (by omega),jh fun n l r => h n (by omega) r⟩

theorem Trace.attain (tr : Trace T s q i j v) (lt : i < j) :
    ∃ n, i ≤ n ∧ n < j ∧ pri T s q n = v.d.val := by
  apply Classical.byContradiction
  intro no
  have pos := tr.le_max i (Nat.le_refl _) lt
  have ne : pri T s q i ≠ v.d.val := fun e => no ⟨i,Nat.le_refl _,lt,e⟩
  have le : v.d.val ≤ v.d.val - 1 := tr.max_le (by
    intro n a b
    have := tr.le_max n a b
    have ne' : pri T s q n ≠ v.d.val := fun e => no ⟨n,a,b,e⟩
    omega)
  omega

def Steps (T : WordTable l) (s : Nat → Fin l) (q : Nat → Q T)
    (i j : Nat) (c : C T) (f : Nat → Nat) :=
  ∀ n, i ≤ n → n < j → f (n+1) = (T.action (q n) (s n) (q (n+1)) c).apply (f n)

theorem Steps.part {c : C T} {f : Nat → Nat} {u a : Nat} (h : Steps T s q i j c f)
    (l : i ≤ u) (r : a ≤ j) : Steps T s q u a c f :=
  fun n x y => h n (by omega) (by omega)

theorem Steps.congr {c : C T} {f : Nat → Nat} {r : Nat → Q T} (h : Steps T s q i j c f)
    (g : Connects q r i j) : Steps T s r i j c f := by
  intro n a b
  rw [← g n a (by omega), ← g (n+1) (by omega) (by omega)]
  exact h n a b

theorem Trace.diff (tr : Trace T s q i j v) {c : C T} {f : Nat → Nat}
    (h : Steps T s q i j c f) :
    ((v.op c).val = 0 → f i = f j) ∧ ((v.op c).val = 1 → f i < f j) := by
  induction tr with
  | empty => simp [zero]
  | @step i _ =>
    rw [h i (by omega) (by omega)]
    unfold edge
    cases he : T.action (q i) (s i) (q (i+1)) c <;> simp [he,opVal,Factor.Greedy.Op.apply]
  | @join i j k v w a b ih jh =>
    obtain ⟨ih0,ih1⟩ := ih (h.part (Nat.le_refl _) b.le)
    obtain ⟨jh0,jh1⟩ := jh (h.part a.le (Nat.le_refl _))
    simp only [add,mx]
    constructor <;> intro H <;> omega

end Index.Sharp.B
