import Index.Sharp.Word

/-! Finite-cut properties of the stabilization cascade used for the
co-Büchi-distance to S-Büchi conversion. -/
namespace Cost.Projection
open Index Index.Round Index.Sharp
variable {l : Nat} {T : WordTable l}

def Skip (T : WordTable l) (a : B.Q T) (x : Fin l) (b : B.Q T) :=
  T.legal a x b = true ∧ ∀ c, T.action a x b c = .hold

def skip (T : WordTable l) (a : B.Q T) (x : Fin l) (b : B.Q T) : Bool :=
  T.legal a x b && !(B.test _ (.fin _) (fun c => decide (T.action a x b c ≠ .hold)))

@[simp] theorem skip_iff {a x b} : skip T a x b = true ↔ Skip T a x b := by
  simp [skip,Skip,B.test,Listing.fin]

def QuietLow (T : WordTable l) (s : Nat → Fin l) (b : Nat) :=
  ∃ q : Nat → B.Q T, T.initial (q 0) = true ∧
    (∀ i, T.legal (q i) (s i) (q (i+1)) = true) ∧
    B.Fits T s q b ∧ Eventually (fun i => Skip T (q i) (s i) (q (i+1)))

def Reachable (T : WordTable l) (M : B.Mat T) (q : B.Q T) :=
  ∃ a v, T.initial a = true ∧ M.has a v q

def reachable (T : WordTable l) (M : B.Mat T) (q : B.Q T) : Bool :=
  B.test _ (.fin _) fun a => B.test _ (B.labs T) fun v => T.initial a && M.has a v q

@[simp] theorem reachable_iff {M : B.Mat T} {q : B.Q T} :
    reachable T M q = true ↔ Reachable T M q := by
  simp [reachable,Reachable]

theorem reachable_one (q : B.Q T) :
    reachable T (B.one T) q = T.initial q := by
  apply Bool.eq_iff_iff.mpr
  rw [reachable_iff]
  simp [Reachable,B.one,and_comm]

/-- Every summarized profile at a finite physical cut has bounded
realisations on the causal computation. -/
theorem summarizeCuts {X : Type} {A : Alg X} {D : Engine A}
    {k r h : Nat} {W : Mode A k} (correct : D.Correct W r h)
    {s : Nat → X} {u q v p} (tr : D.read.Trace s u q v p)
    (rank : ∀ i, A.rank (A.letter (s i)) ≤ r)
    (letters : ∀ i, W.Good i (i+1) (A.letter (s i)) h)
    (allow : W.Accepts (D.read.Checks s u q v k)
      (∀ i, u i = D.read.greedy k (q i) (s i) (v i))) :
    ∀ i, W.Good 0 i (D.total (q i)) (Engine.budget A k r h) := by
  let a : Nat → D.State := fun i => ⟨i,q i,v i⟩
  have edges (i : Nat) : D.Edge W r h (a i) (a (i+1)) (p i) :=
    ⟨A.letter (s i),u i,Nat.lt_succ_self _,rank i,letters i,
      allow.imp (fun g => g i) (fun g => g i),tr.next i,tr.count i,tr.priority i⟩
  have reach (i : Nat) : D.Reach W r h (a i) := by
    induction i with
    | zero =>
      unfold a
      rw [tr.init,funext tr.zero]
      exact .init
    | succ i ih => exact .next ih (edges i)
  exact fun i => correct.summarize (a i) (reach i)

abbrev algebra (T : WordTable l) := B.alg T
abbrev depth (T : WordTable l) := (algebra T).elts.elems.length
abbrev engine (T : WordTable l) := Engine.cascade (algebra T) (depth T)
def prefixBound (T : WordTable l) (k : Nat) := Engine.budget (algebra T) k (depth T) 1

/-- The state of an actual cheap run survives at every cut.
The witness uses its exact interval labels. -/
theorem retains {s : Nat → Fin l} {q : Nat → B.Q T} {k : Nat}
    (initial : T.initial (q 0) = true) (C : Cheap (algebra T) s k)
    (exactProfiles : C.has = B.Has T s q)
    {u z v p} (tr : (engine T).read.Trace s u z v p)
    (checked : (engine T).read.Checks s u z v k) (i : Nat) :
    Reachable T ((engine T).total (z i)) (q i) := by
  have cut := summarizeCuts (Engine.cascade_correct (.cheap C : Mode (algebra T) k)
    (depth T) 1) tr (fun j => (algebra T).rank_le _) C.letter checked i
  change C.has 0 i _ at cut
  rw [exactProfiles] at cut
  obtain ⟨lab,_,entry⟩ := cut
  exact ⟨q 0,lab,initial,entry⟩

/-- The causal computation realizes every state in the finite prefix
product at the same physical cut and within one uniform bound. -/
theorem realizes {s : Nat → Fin l} {k : Nat} {u z v p}
    (tr : (engine T).read.Trace s u z v p)
    (greedy : ∀ i, u i = (engine T).read.greedy k (z i) (s i) (v i))
    {i : Nat} {a : B.Q T} (hit : Reachable T ((engine T).total (z i)) a) :
    ∃ q : Nat → B.Q T, T.initial (q 0) = true ∧ q i = a ∧
      (∀ j < i, T.legal (q j) (s j) (q (j+1)) = true) ∧
      ∀ c j, j ≤ i → B.count T s q c j ≤ prefixBound T k := by
  let R := B.real T s
  have cut := summarizeCuts (Engine.cascade_correct (.real R : Mode (algebra T) k)
    (depth T) 1) tr (fun j => (algebra T).rank_le _) R.letter greedy i
  change B.Ok T s 0 i ((engine T).total (z i)) (prefixBound T k) at cut
  obtain ⟨start,lab,initial,entry⟩ := hit
  obtain ⟨q,atStart,atEnd,trace,weight⟩ := cut start lab a entry
  refine ⟨q,atStart ▸ initial,atEnd,fun j hj => trace.legal j (Nat.zero_le _) hj,?_⟩
  intro c j hj
  simpa [B.count,bCount] using (weight c _ (B.count_steps 0 i c)).1 j (Nat.zero_le _) hj

/-- Realise the cheap-mode semantics with labels of the given run.
The final skip suffix has priority zero, which supplies the existing
cheap-mode signal contract even though the new monitor ignores signals. -/
theorem cheapProfiles {s : Nat → Fin l} {q : Nat → B.Q T} {b : Nat}
    (initial : T.initial (q 0) = true)
    (legal : ∀ i, T.legal (q i) (s i) (q (i+1)) = true)
    (fit : B.Fits T s q b)
    {N : Nat} (quiet : ∀ i ≥ N, T.priority (q i) (s i) (q (i+1)) = 0) :
    ∃ C : Cheap (algebra T) s (B.bound T b), C.has = B.Has T s q := by
  refine ⟨{
    has := B.Has T s q
    color := B.color fit N
    hit := fun i => N ≤ i
    often := fun n => ⟨max n N, Nat.le_max_left .., Nat.le_max_right ..⟩
    empty := ?_
    letter := ?_
    join := ?_
    trim := ?_
    accept := ?_
  },rfl⟩
  · intro i
    exact ⟨_,.empty i,show (B.one T).has (q i) (B.zero T) (q i) by simp [B.one]⟩
  · intro i
    exact ⟨_,.step (legal i),show (B.letter T (s i)).has (q i) _ (q (i+1)) by
      simp [B.letter,legal]⟩
  · rintro i j k x y _ _ ⟨v,hv,mv⟩ ⟨w,hw,mw⟩
    exact ⟨_,.join hv hw,B.mul_iff.mpr ⟨_,v,w,mv,mw,rfl⟩⟩
  · rintro i j k n e _ _ _ ⟨x,hx,mx⟩ ⟨g,hg,mg⟩ ⟨y,hy,my⟩ eq
    obtain ⟨hq,good,_⟩ := B.same eq hg
    rw [← hq] at mg my
    exact ⟨_,.join (.join hx hg) hy,B.sharp_iff.mpr ⟨q j,x,g,y,mx,good,mg,my,rfl⟩⟩
  · rintro i j p x _ ⟨u,_,mu⟩ ⟨v,hv,mv⟩ eq ⟨t,a,b',c⟩
    obtain ⟨hq,good,le⟩ := B.same eq hv
    have start : N ≤ i := le (by omega)
    have h1 := hv.max_le (d := 0) (fun n hn _ => Nat.le_of_eq (quiet n (by omega)))
    have h2 : v.d.val % 2 = 0 := by omega
    rw [← hq] at mv
    exact B.signal_iff.mpr ⟨_,_,u,v,initial,mu,mv,good,h2⟩


end Cost.Projection
