import Index.Sharp.BTrace

/-! A bounded run supplies finite colors and exact profiles for all
intervals. The bit in the color records passage beyond the final
priorities exceeding the recurrent maximum. -/
namespace Index.Sharp.B
variable {l : Nat} {T : WordTable l} {s : Nat → Fin l} {q : Nat → Q T}
variable {i j k b : Nat} {v w : Lab T}

def count (T : WordTable l) (s : Nat → Fin l) (q : Nat → Q T) (c : C T) :=
  bCount (fun n => T.action (q n) (s n) (q (n+1)) c)

theorem count_steps (i j : Nat) (c : C T) : Steps T s q i j c (count T s q c) := by
  intro n _ _; rfl

def colors (T : WordTable l) (b : Nat) :=
  (Listing.fin T.states).prod ((Listing.arr T.counters (.fin (b+1))).prod .bool)

def bound (T : WordTable l) (b : Nat) := (colors T b).elems.length

abbrev Fits (T : WordTable l) (s : Nat → Fin l) (q : Nat → Q T) (b : Nat) :=
  ∀ c n, count T s q c n ≤ b

def color (fit : Fits T s q b) (N i : Nat) : Fin (bound T b) :=
  letI : DecidableEq (C T → Fin (b+1)) := Listing.decFunc (.fin _)
  (colors T b).code (q i,(fun c => ⟨_,Nat.lt_succ_iff.mpr (fit c i)⟩),decide (N ≤ i))

theorem same {fit : Fits T s q b} {N : Nat} (h : color fit N i = color fit N j)
    (tr : Trace T s q i j v) :
    q i = q j ∧ Good v ∧ (N ≤ j → N ≤ i) := by
  letI : DecidableEq (C T → Fin (b+1)) := Listing.decFunc (.fin _)
  have he := congrArg (colors T b).read h
  simp only [color,Listing.read_code,Prod.mk.injEq] at he
  refine ⟨he.1,?_,?_⟩
  · intro c h1
    have hc : count T s q c i = count T s q c j :=
      congrArg Fin.val (congrFun he.2.1 c)
    exact (Nat.ne_of_lt ((tr.diff (count_steps _ _ c)).2 h1)) hc
  · intro H
    exact of_decide_eq_true (he.2.2.trans (decide_eq_true H))

def Has (T : WordTable l) (s : Nat → Fin l) (q : Nat → Q T) (i j : Nat) (m : Mat T) :=
  ∃ v, Trace T s q i j v ∧ m.has (q i) v (q j)

theorem cheap (h : T.machine.low s b) : Nonempty (Cheap (alg T) s (bound T b)) := by
  obtain ⟨q,initial,legal,⟨d,even,recurs,N,cap⟩,fit⟩ := h
  change Nat → Q T at q
  change ∀ i, T.legal (q i) (s i) (q (i+1)) = true at legal
  change ∀ n, ∃ i ≥ n, pri T s q i = d at recurs
  change ∀ i ≥ N, pri T s q i ≤ d at cap
  change Fits T s q b at fit
  refine ⟨{
    has := Has T s q
    color := color fit N
    hit := fun i => N ≤ i ∧ pri T s q i = d
    often := ?_
    empty := ?_
    letter := ?_
    join := ?_
    trim := ?_
    accept := ?_
  }⟩
  · intro n
    obtain ⟨i,hi,e⟩ := recurs (max n N)
    exact ⟨i,by omega,by omega,e⟩
  · intro i
    exact ⟨_,.empty i,show (one T).has (q i) (zero T) (q i) by simp [one]⟩
  · intro i
    exact ⟨_,.step (legal i),show (letter T (s i)).has (q i) _ (q (i+1)) by
      simp [letter,legal]⟩
  · rintro i j k x y _ _ ⟨v,hv,mv⟩ ⟨w,hw,mw⟩
    exact ⟨_,.join hv hw,mul_iff.mpr ⟨_,v,w,mv,mw,rfl⟩⟩
  · rintro i j k n e _ _ _ ⟨x,hx,mx⟩ ⟨g,hg,mg⟩ ⟨y,hy,my⟩ eq
    obtain ⟨hq,good,_⟩ := same eq hg
    rw [← hq] at mg my
    exact ⟨_,.join (.join hx hg) hy,sharp_iff.mpr ⟨q j,x,g,y,mx,good,mg,my,rfl⟩⟩
  · rintro i j p x _ ⟨u,_,mu⟩ ⟨v,hv,mv⟩ eq ⟨t,a,b',c,d'⟩
    obtain ⟨hq,good,le⟩ := same eq hv
    have start := le (by omega)
    have h1 := hv.max_le (d := d) (fun n hn _ => cap n (by omega))
    have h2 := hv.le_max t a b'
    have h3 : v.d.val = d := by omega
    rw [← hq] at mv
    exact signal_iff.mpr ⟨_,_,u,v,initial,mu,mv,good,by rw [h3]; exact even⟩

end Index.Sharp.B
