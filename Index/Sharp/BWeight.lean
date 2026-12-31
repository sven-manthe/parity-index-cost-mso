import Index.Sharp.BCheap

/-! Local counter bounds quantified over all possible entrance charges.
The allowance u is useful for a tail with good loops followed by a single
unrestricted path. -/
namespace Index.Sharp.B

variable {l : Nat} {T : WordTable l} {s : Nat → Fin l} {q r : Nat → Q T}
variable {i j k b d u : Nat} {v w : Lab T}

def Weight (T : WordTable l) (s : Nat → Fin l) (q : Nat → Q T) (i j : Nat)
    (v : Lab T) (u b : Nat) :=
  ∀ c f, Steps T s q i j c f →
    (∀ n, i ≤ n → n ≤ j → f n ≤ max (f i) u + b) ∧ ((v.op c).val = 2 → f j ≤ u+b)

theorem Weight.mono (h : Weight T s q i j v u b) {u' : Nat}
    (hu : u ≤ u') (hb : b ≤ d) : Weight T s q i j v u' d := by
  intro c f step
  obtain ⟨le,stop⟩ := h c f step
  constructor
  · intro n a g
    have := le n a g; omega
  · intro H
    have := stop H; omega

theorem Weight.join (a : Weight T s q i j v 0 b) (z : Weight T s q j k w u d)
    (left : i ≤ j) (right : j ≤ k) (allow : u ≤ b) :
    Weight T s q i k (add v w) 0 (b+d) := by
  intro c f step
  obtain ⟨le,stop⟩ := a c f (step.part (Nat.le_refl _) right)
  obtain ⟨le',stop'⟩ := z c f (step.part left (Nat.le_refl _))
  have := le _ left (Nat.le_refl _)
  constructor
  · intro n g h
    by_cases hn : n ≤ j
    · have := le n g hn; omega
    · have := le' n (by omega) h; omega
  · simp only [add,mx]
    have := le' _ right (Nat.le_refl _)
    intro H
    omega

theorem Weight.loop (hv : Trace T s q i j v) (g : Good v)
    (a : Weight T s q i j v 0 b) (z : Weight T s q j k w b b) (right : j ≤ k) :
    Weight T s q i k (add v w) b b := by
  intro c f step
  obtain ⟨le,stop⟩ := a c f (step.part (Nat.le_refl _) right)
  obtain ⟨le',stop'⟩ := z c f (step.part hv.le (Nat.le_refl _))
  have h0 := (hv.diff (step.part (Nat.le_refl _) right)).1
  have := g c
  constructor
  · intro n h h'
    by_cases hn : n ≤ j
    · have := le n h hn; omega
    · have := le' n (by omega) h'; omega
  · simp only [add,mx]
    have := le' _ right (Nat.le_refl _)
    intro H
    omega

theorem Weight.congr (h : Weight T s q i j v u b) (g : Connects q r i j) :
    Weight T s r i j v u b :=
  fun c f st => h c f (st.congr (fun n a b => (g n a b).symm))

def Path (T : WordTable l) (s : Nat → Fin l) (i j : Nat) (a : Q T) (v : Lab T)
    (z : Q T) (u b : Nat) :=
  ∃ q, q i = a ∧ q j = z ∧ Trace T s q i j v ∧ Weight T s q i j v u b

variable {a p z : Q T}

theorem Path.mono (h : Path T s i j a v z u b) {u' : Nat} (hu : u ≤ u') (hb : b ≤ d) :
    Path T s i j a v z u' d := by
  obtain ⟨q,hq,qz,tr,w⟩ := h
  exact ⟨q,hq,qz,tr,w.mono hu hb⟩

theorem Path.splice (x : Path T s i j a v p 0 b) (y : Path T s j k p w z u d) :
    ∃ q, q i = a ∧ q k = z ∧ Trace T s q i j v ∧ Weight T s q i j v 0 b ∧
      Trace T s q j k w ∧ Weight T s q j k w u d := by
  obtain ⟨q,qi,qj,tr,h⟩ := x
  obtain ⟨r,rj,rk,tr',h'⟩ := y
  let f n := if n ≤ j then q n else r n
  have left : Connects q f i j := fun n _ hn => (ite_eq_left hn).symm
  have right : Connects r f j k := by
    intro n hn _
    unfold f
    split
    · rw [show n=j by omega,rj,qj]
    · rfl
  exact ⟨f,(left _ (Nat.le_refl _) tr.le).symm.trans qi,
    (right _ tr'.le (Nat.le_refl _)).symm.trans rk,
    tr.congr left,h.congr left,tr'.congr right,h'.congr right⟩

theorem Path.join (x : Path T s i j a v p 0 b) (y : Path T s j k p w z u d)
    (hu : u ≤ b) : Path T s i k a (add v w) z 0 (b+d) := by
  obtain ⟨q,hi,hk,tr,h,tr',h'⟩ := x.splice y
  exact ⟨q,hi,hk,.join tr tr',h.join h' tr.le tr'.le hu⟩

theorem Path.loop (x : Path T s i j a v p 0 b) (y : Path T s j k p w z b b)
    (g : Good v) : Path T s i k a (add v w) z b b := by
  obtain ⟨q,hi,hk,tr,h,tr',h'⟩ := x.splice y
  exact ⟨q,hi,hk,.join tr tr',Weight.loop tr g h h' tr'.le⟩

def Ok (T : WordTable l) (s : Nat → Fin l) (i j : Nat) (x : Mat T) (b : Nat) :=
  ∀ a v z, x.has a v z → Path T s i j a v z 0 b

variable {x y : Mat T}

theorem Ok.mono (h : Ok T s i j x b) (le : b ≤ d) :
    Ok T s i j x d := fun a v z m => (h a v z m).mono (Nat.le_refl _) le

theorem Ok.empty (i : Nat) : Ok T s i i (one T) 0 := by
  intro a v z m
  simp only [one,decide_eq_true_eq] at m
  obtain ⟨rfl,rfl⟩ := m
  refine ⟨fun _ => a,rfl,rfl,.empty _,?_⟩
  intro c f _
  simp [zero]
  intro n hn h
  rw [show n=i by omega]; exact Nat.le_refl _

theorem Ok.letter (i : Nat) : Ok T s i (i+1) (letter T (s i)) 1 := by
  intro a v z m
  simp only [B.letter,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨leg,rfl⟩ := m
  let q := fun n => if n = i then a else z
  have ha : q i = a := by simp [q]
  have hz : q (i+1) = z := by simp [q]
  rw [← ha,← hz] at leg ⊢
  refine ⟨q,rfl,rfl,.step leg,?_⟩
  intro c f step
  have he := step i (Nat.le_refl _) (Nat.lt_succ_self _)
  constructor
  · intro n hn h'
    rcases (show n = i ∨ n = i+1 by omega) with rfl|e
    · omega
    · rw [e,he]
      cases T.action (q i) (s i) (q (i+1)) c <;> simp [Factor.Greedy.Op.apply]
  · rw [he]
    cases he' : T.action (q i) (s i) (q (i+1)) c <;>
      simp [edge,he',opVal,Factor.Greedy.Op.apply]

theorem Ok.join (h : Ok T s i j x b) (g : Ok T s j k y d) :
    Ok T s i k (mul x y) (b+d) := by
  intro a v z m
  obtain ⟨p,u,w,hu,hw,rfl⟩ := mul_iff.mp m
  exact (h a u p hu).join (g p w z hw) (Nat.zero_le _)

theorem Ok.trim (h : Ok T s i j x b) (hy : mul y y = y) (hxy : mul x y = x) :
    Ok T s i j (mul x (sharp y)) b := by
  intro a v z m
  obtain ⟨p,u,w,hu,hw,rfl⟩ := mul_iff.mp m
  apply h
  rw [← hxy]
  exact mul_iff.mpr ⟨p,u,w,hu,sub hy hw,rfl⟩

/-- Prepend good loops before the last path, keeping its peak bound
with an entrance allowance of b. The final factor can absorb one
loop using idempotence. -/
theorem Ok.loops (idem : mul x x = x) (g : Good v) (loop : x.has p v p)
    (last : x.has p w z) (parts : Pieces (fun i j => Ok T s i j x b) i j) :
    Path T s i j p (add v w) z b b := by
  induction parts with
  | single _ h =>
    have m : (mul x x).has p (add v w) z := mul_iff.mpr ⟨p,v,w,loop,last,rfl⟩
    rw [idem] at m
    exact (h _ _ _ m).mono (Nat.zero_le _) (Nat.le_refl _)
  | cons _ h _ ih =>
    have u := (h _ _ _ loop).loop ih g
    rwa [← add_assoc,add_self] at u

theorem Ok.stable (idem : mul x x = x) (stable : sharp x = x)
    (parts : Pieces (fun i j => Ok T s i j x b) i j) : Ok T s i j x (2*b) := by
  cases parts with
  | single _ h => exact h.mono (by omega)
  | cons _ h rest =>
    intro a v z m
    rw [← stable] at m
    obtain ⟨p,u,g,w,hu,good,loop,hw,rfl⟩ := sharp_iff.mp m
    rw [add_assoc,show 2*b=b+b by omega]
    exact (h _ _ _ hu).join (Ok.loops idem good loop hw rest) (Nat.le_refl _)

end Index.Sharp.B
