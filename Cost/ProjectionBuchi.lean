import Cost.ProjectionSkip

namespace Cost.Projection
open Index Index.Round Index.Sharp Index.Factor
variable {l : Nat} {T : WordTable l}

abbrev Processor (T : WordTable l) := (engine T).read

private theorem total_start {X : Type} (A : Alg X) (r : Nat) :
    (Engine.cascade A r).total (Engine.cascade A r).start = A.one := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change A.mul ((Engine.cascade A r).total (Engine.cascade A r).start) A.one = A.one
    rw [A.right,ih]

def visit (x : Fin l) (P : Pool T) : Bool := empty (successors x P)

def track (x : Fin l) (P : Pool T) (M : B.Mat T) : Pool T :=
  if visit x P then reachable T M else successors x P

/-- Add one finite set of skip-reachable states and replace the old
parity test by priority two exactly when this set needs reloading. -/
def monitor (T : WordTable l) : Trans (Fin l) :=
  let D := Processor T
  let pools := Listing.arr T.states Listing.bool
  letI : DecidableEq D.Q := D.eqQ
  letI : DecidableEq (Pool T) := (Listing.fin _).decFunc
  { Q := D.Q × Pool T
    C := D.C
    U := D.U
    states := D.states.prod pools
    counters := D.counters
    choices := D.choices
    eqQ := inferInstance
    eqU := D.eqU
    start := (D.start,T.initial)
    step := fun (q,P) x u =>
      let next := D.step q x u
      ((next.1,track x P ((engine T).total next.1)),if visit x P then 2 else 1,next.2.2)
    greedy := fun k (q,_) => D.greedy k q }

def Buchi (T : WordTable l) : SWord (Fin l) := (monitor T).toWord

namespace Monitor
variable {s : Nat → Fin l} {u q v p}
variable (tr : (monitor T).Trace s u q v p)
include tr

theorem baseTrace : ∃ p', (Processor T).Trace s u (fun i => (q i).1) v p' :=
  ⟨_,⟨congrArg Prod.fst tr.init,tr.zero,
    fun i => congrArg Prod.fst (tr.next i),tr.count,fun _ => rfl⟩⟩

theorem update (i : Nat) :
    (q (i+1)).2 = track (s i) (q i).2 ((engine T).total (q (i+1)).1) := by
  have raw := congrArg Prod.snd (tr.next i)
  change _ = track (s i) (q i).2 ((engine T).total ((Processor T).step (q i).1 (s i) (u i)).1) at raw
  have first := congrArg Prod.fst (tr.next i)
  change (q (i+1)).1 = ((Processor T).step (q i).1 (s i) (u i)).1 at first
  rwa [← first] at raw

theorem initial : (q 0).2 = reachable T ((engine T).total (q 0).1) := by
  have h := tr.init
  change q 0 = ((Processor T).start,T.initial) at h
  rw [h]
  change T.initial = reachable T ((engine T).total (engine T).start)
  rw [total_start (algebra T) (depth T)]
  exact funext fun a => (reachable_one a).symm

theorem visits : MaxEven p ↔ Often (fun i => visit (s i) (q i).2 = true) := by
  have priority (i) : p i = if visit (s i) (q i).2 then 2 else 1 := tr.priority i
  constructor
  · rintro ⟨e,even,recurs,_,_⟩
    obtain ⟨i,_,hi⟩ := recurs 0
    rw [priority] at hi
    have eq : e = 2 := by split at hi <;> omega
    intro n
    obtain ⟨i,hi,pr⟩ := recurs n
    rw [priority,eq] at pr
    exact ⟨i,hi,by cases v : visit (s i) (q i).2 <;> simp_all⟩
  · intro often
    refine ⟨2,by omega,?_,0,fun j _ => ?_⟩
    · intro n
      obtain ⟨i,hi,occ⟩ := often n
      exact ⟨i,hi,by rw [priority,occ]; rfl⟩
    · rw [priority]
      split <;> omega

theorem sound (zero : ∀ a x b, Skip T a x b → T.priority a x b = 0)
    {b : Nat} (low : QuietLow T s b)
    (checks : (monitor T).Checks s u q v (B.bound T b)) :
    ¬ MaxEven p := by
  obtain ⟨path,init,legal,fit,N,quiet⟩ := low
  obtain ⟨C,hC⟩ := cheapProfiles init legal fit (fun i hi => zero _ _ _ (quiet i hi))
  obtain ⟨p',base⟩ := baseTrace tr
  have present (i : Nat) : reachable T ((engine T).total (q i).1) (path i) = true :=
    reachable_iff.mpr (retains init C hC base checks i)
  intro accept
  have often := (visits tr).mp accept
  obtain ⟨i,hi,first⟩ := often N
  have stays (j : Nat) (hj : i+1 ≤ j) : (q j).2 (path j) = true := by
    induction hj with
    | refl => rw [update tr]; simpa [track,first] using present (i+1)
    | @step j hj ih =>
      have bound : i+1 ≤ j := hj
      have move : successors (s j) (q j).2 (path (j+1)) = true :=
        successor_iff.mpr ⟨path j,ih,quiet j (by omega)⟩
      rw [update tr]
      simpa [track,visit,member_not_empty move] using move
  obtain ⟨j,hj,bad⟩ := often (i+1)
  have move : successors (s j) (q j).2 (path (j+1)) = true :=
    successor_iff.mpr ⟨path j,stays j hj,quiet j (by omega)⟩
  simp [visit,member_not_empty move] at bad

omit tr in
private theorem splice {s : Nat → Fin l} {i b : Nat} {a : B.Q T}
    (pre : ∃ q : Nat → B.Q T, T.initial (q 0) = true ∧ q i = a ∧
      (∀ j < i, T.legal (q j) (s j) (q (j+1)) = true) ∧
      ∀ c j, j ≤ i → B.count T s q c j ≤ b)
    (tail : ∃ q : Nat → B.Q T, q 0 = a ∧
      ∀ n, Skip T (q n) (s (i+n)) (q (n+1))) : QuietLow T s b := by
  obtain ⟨q,init,atCut,legal,bound⟩ := pre
  obtain ⟨r,start,quiet⟩ := tail
  let path j := if j ≤ i then q j else r (j-i)
  have after (j : Nat) (ge : i ≤ j) : path j = r (j-i) := by
    unfold path
    split
    · have eq : j = i := by omega
      simp [eq,atCut,start]
    · rfl
  have skips (j : Nat) (ge : i ≤ j) : Skip T (path j) (s j) (path (j+1)) := by
    rw [after j ge,after (j+1) (by omega)]
    simpa only [show i+(j-i) = j by omega,show j+1-i = j-i+1 by omega] using quiet (j-i)
  have beforeCount (c : B.C T) (j : Nat) (hj : j ≤ i) :
      B.count T s path c j = B.count T s q c j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (T.action (path j) (s j) (path (j+1)) c).apply (B.count T s path c j) = _
      rw [ih (by omega)]
      simp [path,show j ≤ i by omega,hj,B.count,bCount]
  have afterCount (c : B.C T) (j : Nat) (hj : i ≤ j) :
      B.count T s path c j = B.count T s path c i := by
    induction hj with
    | refl => rfl
    | @step j hj ih =>
      change (T.action (path j) (s j) (path (j+1)) c).apply (B.count T s path c j) = _
      rw [(skips j hj).2 c]
      exact ih
  refine ⟨path,by simp [path,init],fun j => ?_,fun c j => ?_,i,skips⟩
  · by_cases ge : i ≤ j
    · exact (skips j ge).1
    · have lt : j < i := by omega
      simpa [path,Nat.le_of_lt lt,Nat.succ_le_of_lt lt] using legal j lt
  · by_cases ge : i ≤ j
    · rw [afterCount c j ge,beforeCount c i (Nat.le_refl _)]
      exact bound c i (Nat.le_refl _)
    · rw [beforeCount c j (by omega)]
      exact bound c j (by omega)

theorem causal {k : Nat}
    (greedy : ∀ i, u i = (monitor T).greedy k (q i) (s i) (v i))
    (large : ¬QuietLow T s (prefixBound T k)) :
    (monitor T).Checks s u q v k ∧ MaxEven p := by
  refine ⟨?_,?_⟩
  · intro i c
    rw [greedy]
    exact (engine T).safe k (q i).1 (B.letter T (s i)) (v i) c
  apply Classical.byContradiction
  intro reject
  have stop := not_often (fun o => reject ((visits tr).mpr o))
  obtain ⟨n,never,least⟩ := least_nat stop
  have loaded : (q n).2 = reachable T ((engine T).total (q n).1) := by
    cases n with
    | zero => exact initial tr
    | succ j =>
      have load : visit (s j) (q j).2 = true := by
        cases eq : visit (s j) (q j).2
        · have rest (i : Nat) (hi : j ≤ i) : ¬visit (s i) (q i).2 = true := by
            by_cases atJ : i = j
            · simp [atJ,eq]
            · exact never i (by omega)
          have := least j rest
          omega
        · rfl
      rw [update tr]
      simp [track,load]
  have keep (i : Nat) (hi : n ≤ i) : (q (i+1)).2 = successors (s i) (q i).2 := by
    have hv := never i hi
    rw [update tr]
    simp [track,hv]
  have nonempty (i : Nat) (hi : n ≤ i) : empty (q i).2 = false := by
    have h : visit (s i) (q i).2 = false := Bool.eq_false_iff.mpr (never i hi)
    obtain ⟨b,hb⟩ := not_empty.mp h
    obtain ⟨a,ha,_⟩ := successor_iff.mp hb
    exact member_not_empty ha
  obtain ⟨path,starts,suffix⟩ := pool_path keep nonempty
  rw [loaded] at starts
  have entry := reachable_iff.mp starts
  obtain ⟨p',base⟩ := baseTrace tr
  have pre := realizes base greedy entry
  exact large (splice pre ⟨path,rfl,suffix⟩)

end Monitor

/-- The two explicit corrections and the causal resolver for the
S-Büchi translation, measured against the quiet B cost. -/
theorem buchi_word (zero : ∀ a x b, Skip T a x b → T.priority a x b = 0) :
    (∀ b s, QuietLow T s b → ¬∃ u, (Buchi T).high s u (B.bound T b)) ∧
    (∀ k s, ¬QuietLow T s (prefixBound T k) →
      (Buchi T).high s (fun i => (monitor T).resolver k (Odd.pref s i) (s i)) k) := by
  constructor
  · rintro b s low ⟨u,high⟩
    obtain ⟨_,_,_,_,tr,_,out⟩ := (monitor T).decode s u
    obtain ⟨checked,even⟩ := (out _).mp high
    exact Monitor.sound tr zero low checked even
  · intro k s high
    obtain ⟨_,_,_,_,tr,moves,out⟩ :=
      (monitor T).decode s (fun i => (monitor T).resolver k (Odd.pref s i) (s i))
    exact (out _).mpr (Monitor.causal tr ((monitor T).follows tr moves) high)

theorem buchi_priorities (q : Fin (Buchi T).states) (x : Fin l) (u : (Buchi T).Out) :
    let p := (Buchi T).priority q x u
    p = 1 ∨ p = 2 := by
  change (if visit x _ then 2 else 1) = 1 ∨ (if visit x _ then 2 else 1) = 2
  split <;> simp

end Cost.Projection
