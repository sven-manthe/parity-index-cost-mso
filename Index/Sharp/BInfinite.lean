import Index.Sharp.BWeight

/-! Gluing at cofinal physical cuts preserves the exact recurring
priority and gives a uniform bound b+2*d. -/
namespace Index.Sharp.B
variable {l : Nat} {T : WordTable l} {s : Nat → Fin l} {q : Nat → Q T}
variable {t : Nat → Nat} {d b : Nat} {v g : Lab T} {a p : Q T}

private theorem grows (inc : ∀ n, t n < t (n+1)) {i j : Nat} (h : i ≤ j) :
    t i ≤ t j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (inc _))

private theorem cofinal (inc : ∀ n, t n < t (n+1)) (n : Nat) : n ≤ t n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := inc n
    omega

private theorem covers (inc : ∀ n, t n < t (n+1)) (n : Nat) :
    ∃ k, t 0 ≤ n → t k ≤ n ∧ n < t (k+1) := by
  induction n with
  | zero =>
    exact ⟨0,fun h => ⟨h,by have := inc 0; omega⟩⟩
  | succ n ih =>
    by_cases h : t 0 ≤ n
    · obtain ⟨k,g⟩ := ih
      obtain ⟨left,right⟩ := g h
      by_cases nk : n+1 < t (k+1)
      · exact ⟨k,fun _ => ⟨by omega,nk⟩⟩
      · have := inc (k+1)
        exact ⟨k+1,fun _ => ⟨by omega,by omega⟩⟩
    · have := inc 0
      exact ⟨0,fun g => ⟨g,by omega⟩⟩

private theorem glue (inc : ∀ n, t n < t (n+1))
    (start : Path T s 0 (t 0) a v p 0 b)
    (tail : ∀ n, Path T s (t n) (t (n+1)) p g p 0 d) :
    ∃ r, r 0 = a ∧ Trace T s r 0 (t 0) v ∧ Weight T s r 0 (t 0) v 0 b ∧
      ∀ n, Trace T s r (t n) (t (n+1)) g ∧ Weight T s r (t n) (t (n+1)) g 0 d := by
  obtain ⟨q,hq,hp,tr,w⟩ := start
  obtain ⟨z,zh⟩ := Classical.axiomOfChoice tail
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice (covers inc)
  let r := fun i => if i < t 0 then q i else z (k i) i
  have he (j i : Nat) (a : t j ≤ i) (h : i < t (j+1)) : r i = z j i := by
    have le := Nat.le_trans (grows inc (Nat.zero_le j)) a
    obtain ⟨ki,ik⟩ := hk i le
    have eq : k i = j := by
      by_cases y : k i < j
      · have := grows inc (i := k i + 1) (j := j) (by omega)
        omega
      by_cases x : j < k i
      · have := grows inc (i := j+1) (j := k i) (by omega)
        omega
      omega
    unfold r
    rw [ite_eq_right (by omega),eq]
  have pre : Connects q r 0 (t 0) := by
    intro i _ hi
    by_cases h : i < t 0
    · exact (ite_eq_left h).symm
    rw [show i=t 0 by omega,he 0 _ (Nat.le_refl _) (inc 0),hp,(zh 0).1]
  refine ⟨r,(pre 0 (Nat.le_refl _) (Nat.zero_le _)).symm.trans hq,tr.congr pre,w.congr pre,?_⟩
  intro n
  have conn : Connects (z n) r (t n) (t (n+1)) := by
    intro i a h
    by_cases e : i < t (n+1)
    · exact (he n i a e).symm
    rw [show i=t (n+1) by omega,he (n+1) _ (Nat.le_refl _) (inc (n+1)),
        (zh n).2.1,(zh (n+1)).1]
  exact ⟨(zh n).2.2.1.congr conn,(zh n).2.2.2.congr conn⟩

private theorem tail_fit (inc : ∀ n, t n < t (n+1)) (good : Good g)
    (pre : Weight T s q 0 (t 0) v 0 b)
    (tail : ∀ n, Trace T s q (t n) (t (n+1)) g ∧ Weight T s q (t n) (t (n+1)) g 0 d) :
    Fits T s q (b+2*d) := by
  intro c i
  have first := (pre c _ (count_steps _ _ c)).1
  have init : count T s q c 0 = 0 := rfl
  by_cases a : t 0 ≤ i
  · have cut (n : Nat) : count T s q c (t n) ≤ b+d := by
      induction n with
      | zero =>
        have := first (t 0) (Nat.zero_le _) (Nat.le_refl _)
        omega
      | succ n ih =>
        have := good c
        have h0 := ((tail n).1.diff (count_steps _ _ c)).1
        have h2 := ((tail n).2 c _ (count_steps _ _ c)).2
        omega
    obtain ⟨n,h⟩ := covers inc i
    obtain ⟨hn,hi⟩ := h a
    have := ((tail n).2 c _ (count_steps _ _ c)).1 i hn (Nat.le_of_lt hi)
    have := cut n
    omega
  · have := first i (Nat.zero_le _) (by omega)
    omega

private theorem tail_max (inc : ∀ n, t n < t (n+1)) (even : g.d.val % 2 = 0)
    (tail : ∀ n, Trace T s q (t n) (t (n+1)) g) :
    MaxEven (pri T s q) := by
  refine ⟨g.d.val, even, ?_,t 0,?_⟩
  · intro n
    obtain ⟨i,hi,_,e⟩ := (tail n).attain (inc n)
    exact ⟨i,Nat.le_trans (cofinal inc n) hi,e⟩
  · intro i hi
    obtain ⟨n,h⟩ := covers inc i
    exact (tail n).le_max i (h hi).1 (h hi).2

theorem low {P X : Mat T} (inc : ∀ n, t n < t (n+1)) (sig : signal P X)
    (start : Ok T s 0 (t 0) P b) (tail : ∀ n, Ok T s (t n) (t (n+1)) X d) :
    T.machine.low s (b+2*d) := by
  obtain ⟨a,p,v,g,init,pref,loop,good,even⟩ := signal_iff.mp sig
  obtain ⟨q,hq,tr,w,h⟩ := glue inc (start a v p pref) (fun n => tail n p g p loop)
  refine ⟨q,?_,?_,tail_max inc even (fun n => (h n).1),tail_fit inc good w h⟩
  · change T.initial (q 0) = true
    rwa [hq]
  · intro i
    by_cases hi : t 0 ≤ i
    · obtain ⟨n,f⟩ := covers inc i
      exact (h n).1.legal i (f hi).1 (f hi).2
    exact tr.legal i (Nat.zero_le _) (by omega)

def real (T : WordTable l) (s : Nat → Fin l) :
    Real (alg T) s (T.machine.low s) where
  ok := Ok T s
  mono h a := Ok.mono a h
  empty := Ok.empty
  letter := Ok.letter
  join _ _ a b := Ok.join a b
  trim _ idem xy a := Ok.trim a idem xy
  stable := Ok.stable
  accept _ := low

end Index.Sharp.B

namespace Index.Sharp

/-- Concrete model for any finite B-parity word table. -/
def model {l : Nat} (T : WordTable l) : Model T where
  alg := B.alg T
  bound := B.bound T
  cheap := B.cheap
  real := B.real T

end Index.Sharp
