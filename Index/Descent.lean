import Index.Recurrent
import Index.Raw

/-! No partition into intervals is assumed. Start at a least sample among
the recurrent even hits. Even another occurrence of the same emission
is allowed in the middle of the comparison. -/
namespace Index.Round

def candidate (K : Nat) (f : Nat → Action) (raw : Nat → Nat) (i : Nat) :=
  update K (f i).n (f i).inc (raw i)

def innerAt (K u d : Nat) (f : Nat → Action) (raw : Nat → Nat) (i : Nat) :=
  Routes K u d (candidate K f raw i) (raw (i+1))

variable {i j k l d N K u v h P : Nat} {raw : Nat → Nat} {f : Nat → Action}
  {hit mark : Nat → Prop}

theorem inner_window (hij : i ≤ j) (fit : ∀ t ≥ i, Fits l (f t))
    (ok : ∀ t, i ≤ t → t < j → innerAt K u (k+l) f raw t) :
    Inner K u k l (raw i) (window f i j) (raw j) := by
  induction hij with
  | refl => simp [window]; exact .start
  | @step j hj ih =>
    rw [window_snoc hj]
    exact .step _ (ih (fun t ht lt => ok t ht (by omega))) (fit j hj).1
      (fit j hj).2 (ok j hj (by omega))

theorem prefix_finite (full : ∃ B, Ceiling K v (k+l) i B) :
    ∃ P, Ceiling K v k (drop K l i) P := by
  obtain ⟨B,hg,hi,_⟩ := full
  obtain ⟨_,_,_,hp,_⟩ := hg.split
  exact ceiling_exists hp (drop_mono hi)

theorem candidate_le (s : StreamSafe (k+l) h f hit)
    (hv : u+h+(u+h) < K) (fit : ∀ t ≥ i, Fits l (f t))
    (clear : (f i).n = l) (hp : Ceiling K (u+h) k (drop K l (raw i)) P)
    (hij : i ≤ j) (ok : ∀ t, i ≤ t → t < j → innerAt K u (k+l) f raw t) :
    candidate K f raw j ≤ pack K P (List.replicate l (u+h)) := by
  have he : candidate K f raw i = update K l 0 (raw i) := by
    unfold candidate
    rw [(fit i (Nat.le_refl i)).2 clear,clear]
  by_cases same : j = i
  · rw [same,he]
    exact (opening hp hv).2.1
  have start := ok i (Nat.le_refl _) (by omega)
  unfold innerAt at start
  rw [he] at start
  have r := inner_window (i := i+1) (j := j) (l := l) (k := k) (K := K) (u := u)
    (by omega) (fun t ht => fit t (by omega)) (fun t ht lt => ok t (by omega) lt)
  have last : Inner K u k l (raw (i+1)) (window f (i+1) (j+1)) (candidate K f raw j) := by
    rw [window_snoc (by omega)]
    exact .step _ r (fit j hij).1 (fit j hij).2 (fun _ _ hle => hle)
  exact (sample_first hp hv start
    (last.segment (s.part (by omega) (by omega)))).1

/-- On an interval beginning with a hit and containing a mark, up to
the first diversion and after the last contact all routes are inner.
Between them only a strict comparison of endpoints is needed. -/
def Gap (K u d h : Nat) (f : Nat → Action) (raw : Nat → Nat)
    (hit mark : Nat → Prop) : Prop :=
  ∀ a b, hit a → (∃ t, a ≤ t ∧ t < b ∧ mark t) →
    ∃ i j, a ≤ i ∧ i ≤ j ∧ j < b ∧
      (∀ t, a ≤ t → t < i → innerAt K u d f raw t) ∧
      (¬Routes K (u+h) d (raw (j+1)) (candidate K f raw i)) ∧
      (∀ t, j < t → t < b → innerAt K u d f raw t)

private theorem from_least (s : StreamSafe (k+l) h f hit)
    (hv : u+h+(u+h) < K)
    (finite : ∀ i, ∃ B, Ceiling K (u+h) (k+l) (raw i) B)
    (gap : Gap K u (k+l) h f raw hit mark)
    (fit : ∀ t ≥ N, Fits l (f t))
    (often : Often (fun t => hit t ∧ (f t).n = l ∧ (f t).inc = 0)) :
    Eventually (fun t => ¬mark t) := by
  let sampled (t : Nat) := N ≤ t ∧ hit t ∧ (f t).n = l ∧ (f t).inc = 0
  have exists_sample : ∃ p, ∃ t, sampled t ∧ Ceiling K (u+h) k (drop K l (raw t)) p := by
    obtain ⟨t,ht,he⟩ := often N
    obtain ⟨p,hp⟩ := prefix_finite (finite t)
    exact ⟨p,t,⟨ht,he⟩,hp⟩
  obtain ⟨p,⟨a,ha,hp⟩,least⟩ := least_nat exists_sample
  obtain ⟨hna,hitA,clear,_⟩ := ha
  refine ⟨a,?_⟩
  intro t ht bad
  obtain ⟨b,hb,hitB⟩ := often (t+1)
  obtain ⟨i,j,hi,hij,hjb,left,strict,right⟩ := gap a b hitA ⟨t,ht,hb,bad⟩
  have le := candidate_le s hv (fun r hr => fit r (by omega)) clear hp hi left
  obtain ⟨c,hc⟩ := finite (j+1)
  have lt : c < candidate K f raw i :=
    Nat.lt_of_not_ge (fun hle => strict ((routes_iff hc).mpr hle))
  have r := inner_window (k := k) (l := l) (i := j+1) (j := b) hjb
    (fun r hr => fit r (by omega)) (fun r hr hbr => right r hr hbr)
  obtain ⟨q,hq,hlt⟩ := strict_drop hc (Nat.lt_of_lt_of_le lt le)
    (r.segment (s.part (by omega) hjb))
  exact Nat.not_le_of_lt hlt (least q ⟨b,⟨by omega,hitB⟩,hq⟩)

theorem finite_marks (s : StreamSafe d h f hit) (hits : Often hit)
    (hv : u+h+(u+h) < K) (finite : ∀ i, ∃ B, Ceiling K (u+h) d (raw i) B)
    (gap : Gap K u d h f raw hit mark) :
    Eventually (fun t => ¬mark t) := by
  obtain ⟨l,hl,N,fit,often⟩ := s.recurrent hits
  obtain ⟨k,he⟩ : ∃ k, d = k+l := ⟨d-l,by omega⟩
  subst d
  exact from_least s hv finite gap fit often
end Index.Round
