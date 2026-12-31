import Index.Sampling

/-! Connect the interval comparisons to safety on arbitrary subwords. -/
namespace Index.Round

/-- An action encodes a priority by the number of lower odd digits and
an increment bit. A blank is (0,0). Position 0 is least significant. -/
structure Action where
  n : Nat
  inc : Nat
  bit : inc ≤ 1

def occ (i : Nat) (a : Action) := if a.n = i then a.inc else 0

def Safe (l h : Nat) (w : List Action) :=
  ∀ i, i < l → ∀ left mid right, w = left ++ mid ++ right →
    (∀ a ∈ mid, a.n ≤ i) → (mid.map (occ i)).sum ≤ h

def counts (l : Nat) (w : List Action) :=
  w.foldl (fun ds a => tick a.n a.inc ds) (List.replicate l 0)

def digit : List Nat → Nat → Nat
  | [], _ => 0
  | d :: _, 0 => d
  | _ :: ds, i+1 => digit ds i

variable {l h K u k x y z P i : Nat} {a : Action} {w : List Action} {ds : List Nat}

theorem tick_digit (hi : i < ds.length) :
    digit (tick a.n a.inc ds) i =
      if a.n ≤ i then digit ds i + occ i a else 0 := by
  obtain ⟨n,b,hb⟩ := a
  induction ds generalizing n i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i <;> cases n <;> simp [tick,digit,occ]
    rename_i i n
    simpa [occ] using ih (Nat.lt_of_succ_lt_succ hi) n

theorem counts_snoc :
    counts l (w ++ [a]) = tick a.n a.inc (counts l w) := by
  simp [counts]

private theorem snoc_induction {motive : List Action → Prop} (w : List Action)
    (nil : motive []) (append_singleton : ∀ w a, motive w → motive (w ++ [a])) :
    motive w := by
  suffices hh : ∀ v, motive (List.reverse v) by simpa using hh w.reverse
  intro v
  induction v with
  | nil => exact nil
  | cons a v ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem counts_length : (counts l w).length = l := by
  induction w using snoc_induction with
  | nil => simp [counts]
  | append_singleton w a ih => rw [counts_snoc,tick_length,ih]

/-- Every current count is witnessed by a suffix with no higher priority. -/
theorem counts_suffix (hi : i < l) :
    ∃ left mid, w = left ++ mid ∧ (∀ a ∈ mid, a.n ≤ i) ∧
      digit (counts l w) i = (mid.map (occ i)).sum := by
  induction w using snoc_induction with
  | nil =>
    refine ⟨[],[],rfl,by simp,?_⟩
    simp [counts]
    induction l generalizing i with
    | zero => omega
    | succ l ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih (by omega)
  | append_singleton w a ih =>
    rw [counts_snoc, tick_digit (by rw [counts_length]; exact hi)]
    split
    · obtain ⟨left,mid,he,hm,hd⟩ := ih
      refine ⟨left,mid ++ [a],by rw [he,List.append_assoc],?_,by simp [hd]⟩
      intro b hb
      rcases List.mem_append.mp hb with hh|hh
      · exact hm b hh
      · simp at hh
        subst b
        assumption
    · exact ⟨w ++ [a],[],by simp,by simp,by simp⟩

theorem within_of_digit (hd : ∀ i, i < ds.length → digit ds i ≤ h) : Within h ds := by
  induction ds with
  | nil => simp [Within]
  | cons d ds ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hd 0 (by simp)
    · exact ih (fun j hj => hd (j+1) (Nat.succ_lt_succ hj)) i hi

theorem Safe.within (hs : Safe l h w) : Within h (counts l w) := by
  apply within_of_digit
  rw [counts_length]
  intro i hi
  obtain ⟨left,mid,he,hm,hd⟩ := counts_suffix (w := w) hi
  rw [hd]
  exact hs i hi left mid [] (by simp [he]) hm

theorem Safe.init (hs : Safe l h (w ++ [a])) : Safe l h w := by
  intro i hi left mid right he
  exact hs i hi left mid (right ++ [a]) (by rw [he,List.append_assoc])

/-- After the opening hit and its routing, until just before the next
occurrence of that priority. The final route can be identity to inspect
the incoming candidate without assuming anything about its actual route. -/
inductive Inner (K u k l x : Nat) : List Action → Nat → Prop
  | start : Inner K u k l x [] x
  | step {w : List Action} {y z : Nat} (a : Action) : Inner K u k l x w y → a.n ≤ l →
      (a.n = l → a.inc = 0) →
      Routes K u (k+l) (update K a.n a.inc y) z → Inner K u k l x (w ++ [a]) z

theorem Inner.segment (r : Inner K u k l x w z) (hs : Safe l h w) :
    Segment K u k l h x z (counts l w) := by
  induction r with
  | start => exact .start
  | step a _ hn hi route ih =>
    have hw := hs.within
    rw [counts_snoc] at hw ⊢
    exact .step (ih hs.init) hn hi a.bit hw route

theorem interval (hp : Ceiling K (u+h) k (drop K l x) P)
    (hv : u+h+(u+h) < K) (start : Routes K u (k+l) (update K l 0 x) y)
    (r : Inner K u k l y w z) (hs : Safe l h w) :
    (∃ B, Ceiling K (u+h) (k+l) z B ∧ B ≤ pack K P (List.replicate l (u+h))) ∧
    NextLE K (u+h) k l z P :=
  ⟨(sample_first hp hv start (r.segment hs)).2, no_failure hp hv start (r.segment hs)⟩

/-- The suffix after re-routing can start anywhere below the incoming
outer ceiling, strictly. The two words may have different lengths. -/
theorem interval_strict {b c t final : Nat} {tail : List Action}
    (hp : Ceiling K (u+h) k (drop K l x) P)
    (hv : u+h+(u+h) < K) (start : Routes K u (k+l) (update K l 0 x) y)
    (r : Inner K u k l y w z) (hs : Safe l h w)
    (before : Ceiling K (u+h) (k+l) z b)
    (after : Ceiling K (u+h) (k+l) t c) (strict : c < b)
    (s : Inner K u k l t tail final) (ht : Safe l h tail) :
    ∃ q, Ceiling K (u+h) k (drop K l final) q ∧ q < P :=
  strict_drop after (Nat.lt_of_lt_of_le strict
    (before.2.2 _ (opening hp hv).1 (sample_first hp hv start (r.segment hs)).1))
    (s.segment ht)
end Index.Round
