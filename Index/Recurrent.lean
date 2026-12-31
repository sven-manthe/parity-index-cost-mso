import Index.Interval

/-! On a safe path with infinitely many hits, some recurrent even action
eventually bounds all actions. Blanks and hits clearing no digits must
still be distinguished. -/
namespace Index.Round

def Often (p : Nat → Prop) := ∀ n, ∃ i ≥ n, p i
def Eventually (p : Nat → Prop) := ∃ n, ∀ i ≥ n, p i

theorem not_often {p : Nat → Prop} (hp : ¬ Often p) : Eventually (fun i => ¬ p i) := by
  simpa [Often,Eventually] using hp

theorem least_nat {p : Nat → Prop} (hp : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i, p i → n ≤ i := by
  obtain ⟨n,hn⟩ := hp
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ i, p i → n ≤ i
    · exact ⟨n,hn,h⟩
    · simp at h
      obtain ⟨i,hi,lt⟩ := h
      exact ih i lt hi

theorem greatest_nat {p : Nat → Prop} (hp : ∃ n, p n) {b : Nat} (hb : ∀ i, p i → i ≤ b) :
    ∃ n, p n ∧ ∀ i, p i → i ≤ n := by
  obtain ⟨m,⟨n,hn,he⟩,hm⟩ := least_nat (p := fun m => ∃ n, p n ∧ m = b-n)
    (by obtain ⟨n,h⟩ := hp; exact ⟨_,n,h,rfl⟩)
  refine ⟨n,hn,fun i hi => ?_⟩
  have := hm _ ⟨i,hi,rfl⟩
  have := hb i hi
  omega

def window (f : Nat → α) (i j : Nat) := (List.range' i (j-i)).map f

variable {i j k l d h : Nat} {f : Nat → Action} {hit : Nat → Prop}

theorem window_join {a : Nat → α} (hij : i ≤ j) (hjk : j ≤ k) :
    window a i k = window a i j ++ window a j k := by
  unfold window
  rw [← List.map_append]
  have e := List.range'_append (s := i) (m := j-i) (n := k-j) (step := 1)
  rw [Nat.one_mul,show i+(j-i)=j by omega,show j-i+(k-j)=k-i by omega] at e
  rw [e]

theorem window_snoc {a : Nat → α} (hij : i ≤ j) :
    window a i (j+1) = window a i j ++ [a j] := by
  rw [window_join hij (Nat.le_succ j)]
  simp [window]

theorem window_mem {x : α} {a : Nat → α} (hx : x ∈ window a i j) :
    ∃ r, i ≤ r ∧ r < j ∧ x = a r := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
  simp at hr
  exact ⟨r,by omega,by omega,rfl⟩

def Fits (d : Nat) (a : Action) := a.n ≤ d ∧ (a.n = d → a.inc = 0)

/-- Only a hit may have a nontrivial update. The converse fails for
even emissions below all odd priorities. -/
structure StreamSafe (d h : Nat) (f : Nat → Action) (hit : Nat → Prop) : Prop where
  fits : ∀ i, Fits d (f i)
  blank : ∀ i, ¬hit i → (f i).n = 0 ∧ (f i).inc = 0
  safe : ∀ n, Safe d h (window f 0 n)

theorem StreamSafe.part (s : StreamSafe d h f hit) (hl : l ≤ d) (hij : i ≤ j) :
    Safe l h (window f i j) := by
  intro t ht left mid right he
  apply s.safe j t (by omega) (window f 0 i ++ left) mid right
  rw [window_join (Nat.zero_le i) hij,he]
  simp [List.append_assoc]

private theorem bounded_hits (s : StreamSafe d h f hit) (hl : l < d)
    (bound : ∀ t ≥ i, (f t).n ≤ l) :
    Eventually (fun t => (f t).n = l → (f t).inc = 0) := by
  let total (j : Nat) := ((window f i j).map (occ l)).sum
  obtain ⟨m,⟨j,hj,rfl⟩,hm⟩ := greatest_nat
    (p := fun m => ∃ j ≥ i, total j = m) (b := h) ⟨_,i,Nat.le_refl _,rfl⟩ (by
      rintro m ⟨j,hj,rfl⟩
      apply s.part (Nat.le_refl d) hj l hl [] (window f i j) [] (by simp)
      intro a ha
      obtain ⟨t,ht,_,rfl⟩ := window_mem ha
      exact bound t ht)
  refine ⟨j,fun r hr he => ?_⟩
  have ht := hm _ ⟨r+1,by omega,rfl⟩
  unfold total at ht
  rw [window_snoc (show i ≤ r by omega),window_join hj hr] at ht
  simp [occ,he] at ht
  omega

/-- Minimize the eventual upper bound on the number of cleared digits.
At this bound the incrementing action cannot recur by finite safety. -/
theorem StreamSafe.recurrent (s : StreamSafe d h f hit) (hh : Often hit) :
    ∃ l ≤ d, ∃ N, (∀ i ≥ N, Fits l (f i)) ∧
      Often (fun i => hit i ∧ (f i).n = l ∧ (f i).inc = 0) := by
  obtain ⟨l,⟨n,hn⟩,least⟩ := least_nat
    (p := fun l => Eventually (fun i => (f i).n ≤ l))
    ⟨d,0,fun i _ => (s.fits i).1⟩
  have hl := least d ⟨0,fun i _ => (s.fits i).1⟩
  have hinc : Eventually (fun t => (f t).n = l → (f t).inc = 0) := by
    by_cases he : l = d
    · subst l
      exact ⟨0,fun i _ => (s.fits i).2⟩
    exact bounded_hits s (by omega) hn
  obtain ⟨m,hm⟩ := hinc
  refine ⟨l,hl,max n m,fun i hi => ⟨hn i (by omega),hm i (by omega)⟩,?_⟩
  intro r
  by_cases hz : l = 0
  · obtain ⟨i,hi,hit'⟩ := hh (max r (max n m))
    have hi' := hn i (by omega)
    exact ⟨i,by omega,hit',by omega,hm i (by omega) (by omega)⟩
  by_cases yes : ∃ i ≥ r, hit i ∧ (f i).n = l ∧ (f i).inc = 0
  · exact yes
  exfalso
  have := least (l-1) (by
    refine ⟨max r (max n m),fun i hi => ?_⟩
    have hu := hn i (by omega)
    by_cases hi' : (f i).n = l
    · have hhit : hit i := by
        apply Classical.byContradiction
        intro hno
        have := (s.blank i hno).1
        omega
      exact False.elim (yes ⟨i,by omega,hhit,hi',hm i (by omega) hi'⟩)
    omega)
  omega
end Index.Round
