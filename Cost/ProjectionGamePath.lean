import Cost.ProjectionGameWord

namespace Cost.Projection.GameWord
open Index Index.Round Index.Sharp Index.Factor
open Cost.Game
variable {G : Cost.Game} {t : G.Tree} {T : G.Table} {root : Fin G.states}
variable {s : G.Trace} {b : Nat}

def traceRay (t : G.Tree) (T : G.Table) (s : G.Trace) : Nat → Bool :=
  fun i => (G.edge (t (s.v i).1.1) (s.v i).1.2 (s.a i) (T.reply (s.v i).1 (s.a i))).1

def traceState (t : G.Tree) (T : G.Table) (s : G.Trace) : Nat → State G
  | 0 => active G (s.v 0).1.2 .skip
  | i+1 => active G (s.v (i+1)).1.2 (action t T (s.v i).1 (s.a i))

theorem trace_pref (start : s.v 0 = (([],root),0)) (i : Nat)
    (live : ∀ j < i, Live t T s j) : Odd.pref (traceRay t T s) i = (s.v i).1.1 := by
  induction i with
  | zero => simp [start]
  | succ i ih =>
    rw [Odd.pref_succ,ih (fun j hj => live j (by omega))]
    exact (congrArg (fun z : G.Vertex => z.1.1) ((live i (by omega)).2.2)).symm

theorem from_live {i : Nat} (pref : Odd.pref (traceRay t T s) i = (s.v i).1.1)
    (live : Live t T s i) :
    step G (traceState t T s i) (input G t T (traceRay t T s) i)
      (traceState t T s (i+1)) = true := by
  have fact : ∀ o : Cost.Op,
      step G (active G (s.v i).1.2 o) (input G t T (traceRay t T s) i)
        (traceState t T s (i+1)) = true := by
    intro o
    apply (step_active ..).mpr
    refine ⟨s.a i,?_,.inl ?_⟩
    · simpa only [input,pref,legal] using live.1
    · refine ⟨by simpa only [chosen,input,pref,Cost.Game.listed] using live.2.1,by simp [edge,chosen,input,pref,traceRay],?_⟩
      have dest := congrArg (fun x : G.Vertex => x.1.2) live.2.2
      change (s.v (i+1)).1.2 = _ at dest
      simp only [traceState,edge,chosen,input,pref]
      rw [dest]
      rfl
  cases i with
  | zero => exact fact .skip
  | succ i => exact fact _

theorem from_stop {i : Nat} (pref : Odd.pref (traceRay t T s) i = (s.v i).1.1)
    (stop : Stop t s i) :
    step G (traceState t T s i) (input G t T (traceRay t T s) i) (idle G) = true := by
  have stepAt : ∀ o : Cost.Op,
      step G (active G (s.v i).1.2 o) (input G t T (traceRay t T s) i) (idle G) = true := by
    intro o
    apply (step_active ..).mpr
    exact ⟨s.a i,by simpa only [input,pref,legal] using stop.1,.inr
      ⟨by simpa only [Stops,input,pref,Cost.Game.listed] using stop.2,rfl⟩⟩
  cases i with
  | zero => exact stepAt .skip
  | succ i => exact stepAt _

theorem count_matches {q : Nat → State G} {i : Nat}
    (start : s.v 0 = (([],root),0)) (live : ∀ j < i, Live t T s j)
    (action_eq : ∀ j < i, (q (j+1)).2 = action t T (s.v j).1 (s.a j)) :
    bCount (fun j => counter (q (j+1)).2) i = (s.v i).2 / 2 := by
  induction i with
  | zero => simp [start,bCount]
  | succ i ih =>
    have next := congrArg Prod.snd ((live i (by omega)).2.2)
    change (s.v (i+1)).2 = (action t T (s.v i).1 (s.a i)).pack (s.v i).2 at next
    rw [bCount,action_eq i (by omega),counter_act,next,Cost.Op.charge,
      ih (fun j hj => live j (by omega)) (fun j hj => action_eq j (by omega))]

theorem cheap_to_quiet (cheap : Cheap t T ([],root) b) :
    ∃ δ, Quiet G root (input G t T δ) b := by
  obtain ⟨s,start,finish⟩ := cheap
  let δ := traceRay t T s
  refine ⟨δ,?_⟩
  rcases finish with ⟨n,stop,live,cap⟩ | ⟨live,quiet,cap⟩
  · let q i := if i ≤ n then traceState t T s i else idle G
    have leg (i : Nat) : step G (q i) (input G t T δ i) (q (i+1)) = true := by
      by_cases hi : i < n
      · have hp := trace_pref start i (fun j hj => live j (by omega))
        simpa [q,Nat.le_of_lt hi,Nat.succ_le_of_lt hi] using from_live hp (live i hi)
      · by_cases eq : i = n
        · subst i
          have hp := trace_pref start n live
          simpa [q,δ,show ¬ n+1 ≤ n by omega] using from_stop (T := T) hp stop
        · have hn : n < i := by omega
          simp [q,show ¬ i ≤ n by omega,show ¬ i+1 ≤ n by omega]
    have zero : q 0 = active G root .skip := by simp [q,traceState,start]
    have after (j : Nat) (hj : n ≤ j) :
        bCount (fun l => counter (q (l+1)).2) j = bCount (fun l => counter (q (l+1)).2) n := by
      induction hj with
      | refl => rfl
      | @step j hj ih =>
        have ge : n ≤ j := hj
        have hnone : ¬ j+1 ≤ n := by omega
        simpa [bCount,q,hnone,idle,counter,Greedy.Op.apply] using ih
    have before (j : Nat) (hj : j ≤ n) :
        bCount (fun l => counter (q (l+1)).2) j = (s.v j).2 / 2 :=
      count_matches start (fun l hl => live l (by omega))
        (fun l hl => by simp [q,traceState,active,show l+1 ≤ n by omega])
    refine ⟨q,zero,leg,fun i => ?_,n,fun i hi => ?_⟩
    · by_cases hi : i ≤ n
      · rw [before i hi]
        exact cap i hi
      · rw [after i (by omega),before n (Nat.le_refl _)]
        exact cap n (Nat.le_refl _)
    · simp [q,idle,show ¬ i+1 ≤ n by omega]
  · have zero : traceState t T s 0 = active G root .skip := by simp [traceState,start]
    exact ⟨traceState t T s,zero,
      fun i => from_live (trace_pref start i (fun j _ => live j)) (live i),
      fun i => by rw [count_matches start (fun j _ => live j) (fun _ _ => rfl)]; exact cap i,
      quiet⟩

private def packed (q : Nat → State G) : Nat → Nat
  | 0 => 0
  | i+1 => (q (i+1)).2.pack (packed q i)

private theorem packed_count (q : Nat → State G) (i : Nat) :
    packed q i / 2 = bCount (fun j => counter (q (j+1)).2) i := by
  induction i with
  | zero => simp [packed,bCount]
  | succ i ih => rw [packed,Cost.Op.charge,ih,bCount,counter_act]

theorem quiet_to_cheap {δ : Nat → Bool} (run : Quiet G root (input G t T δ) b) :
    Cheap t T ([],root) b := by
  obtain ⟨q,init,legal,cap,quiet⟩ := run
  let a i := (q i).1.getD root
  have stepActive (i : Nat) (h : (q i).1 = some (a i)) :
      ∃ m, G.enabled (t (Odd.pref δ i)) (a i) m = true ∧
        (LiveEdge G (input G t T δ i) (a i) m (q (i+1)) ∨
         (Stops G (input G t T δ i) (a i) m ∧ q (i+1) = idle G)) := by
    have eq : q i = active G (a i) (q i).2 := Prod.ext h rfl
    have hstep := legal i
    rw [eq] at hstep
    exact (step_active ..).mp hstep
  obtain ⟨fallback,_⟩ := stepActive 0 (by simp [a,init,active])
  have moves (i : Nat) :
      ∃ m, (q i).1 = some (a i) →
        G.enabled (t (Odd.pref δ i)) (a i) m = true ∧
          (LiveEdge G (input G t T δ i) (a i) m (q (i+1)) ∨
           (Stops G (input G t T δ i) (a i) m ∧ q (i+1) = idle G)) := by
    by_cases h : (q i).1 = some (a i)
    · obtain ⟨m,hm⟩ := stepActive i h
      exact ⟨m,fun _ => hm⟩
    · exact ⟨fallback,fun x => False.elim (h x)⟩
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice moves
  let s : G.Trace := ⟨fun i => ((Odd.pref δ i,a i),packed q i),m⟩
  have start : s.v 0 = (([],root),0) := by simp [s,a,init,active,packed]
  have actualLive (i : Nat) (h : (q i).1 = some (a i)) (hn : (q (i+1)).1 ≠ none) :
      Live t T s i := by
    obtain ⟨leg,edge | ⟨_,bad⟩⟩ := hm i h
    · refine ⟨leg,edge.1,?_⟩
      have direction := edge.2.1
      have arrival := edge.2.2
      have dest := congrArg (fun st : State G => st.1.getD root) arrival
      have operation := congrArg Prod.snd arrival
      change (a (i+1)) = _ at dest
      change (q (i+1)).2 = _ at operation
      change ((Odd.pref δ (i+1),a (i+1)),packed q (i+1)) = _
      rw [Odd.pref_succ,packed,dest,operation]
      change (GameWord.edge G (input G t T δ i) (a i) (m i)).1 = δ i at direction
      rw [← direction]
      rfl
    · exact False.elim (hn (by rw [bad]; rfl))
  have actualStop (i : Nat) (ha : (q i).1 = some (a i)) (hn : (q (i+1)).1 = none) :
      Stop t s i := by
    obtain ⟨leg,edge | ⟨stop,_⟩⟩ := hm i ha
    · have eq := congrArg Prod.fst edge.2.2
      rw [hn] at eq
      cases eq
    · exact ⟨leg,stop⟩
  have isActive (i : Nat) (h : (q i).1 ≠ none) : (q i).1 = some (a i) := by
    cases eq : (q i).1
    · contradiction
    · simp [a,eq]
  have bounded (i : Nat) : (s.v i).2 / 2 ≤ b := by
    change packed q i / 2 ≤ b
    rw [packed_count]
    exact cap i
  have active0 : (q 0).1 ≠ none := by simp [init,active]
  refine ⟨s,start,?_⟩
  by_cases stops : ∃ n, (q (n+1)).1 = none
  · obtain ⟨n,h,first⟩ := least_nat stops
    have activeUntil (i : Nat) (hi : i ≤ n) : (q i).1 ≠ none := by
      cases i with
      | zero => exact active0
      | succ i => exact fun stop => Nat.not_le_of_lt (by omega) (first i stop)
    exact .inl ⟨n,actualStop n (isActive n (activeUntil n (Nat.le_refl _))) h,
      fun i hi => actualLive i (isActive i (activeUntil i (by omega))) (activeUntil (i+1) (by omega)),
      fun i _ => bounded i⟩
  · have activeAll (i : Nat) : (q i).1 ≠ none := by
      cases i with
      | zero => exact active0
      | succ i => exact fun h => stops ⟨i,h⟩
    have live i := actualLive i (isActive i (activeAll i)) (activeAll (i+1))
    refine .inr ⟨live,?_,bounded⟩
    obtain ⟨n,h⟩ := quiet
    refine ⟨n,fun i hi => ?_⟩
    obtain ⟨_,edge | ⟨_,bad⟩⟩ := hm i (isActive i (activeAll i))
    · exact (congrArg Prod.snd edge.2.2).symm.trans (h i hi)
    · exact False.elim (activeAll (i+1) (by rw [bad]; rfl))

theorem cheap_iff : Cheap t T ([],root) b ↔ ∃ δ, Quiet G root (input G t T δ) b :=
  ⟨cheap_to_quiet,fun ⟨_,h⟩ => quiet_to_cheap h⟩

end Cost.Projection.GameWord
