import Cost.Counter

namespace Cost.Counter
open Index Index.Round
variable {C : Type} {d h n i k : Nat} {order : Nat → List C} {v : Nat → Values C}
  {op : Nat → Ops C} {f : Nat → Action}

/-- Trace of the permutation and counter updates on a finite prefix. -/
structure Trace (d : Nat) (order : Nat → List C) (v : Nat → Values C)
    (op : Nat → Ops C) (f : Nat → Action) (n : Nat) : Prop where
  len : ∀ j ≤ n, (order j).length = d
  permute : ∀ j < n, order (j+1) = shuffle (op j) (order j)
  update : ∀ j < n, v (j+1) = act (op j) (v j)
  output : ∀ j < n, f j = emit (op j) (order j)

theorem position (l : List C) (lt : i < l.length) :
    ∃ (a b : List C) (x : C), l = a ++ x::b ∧ b.length = i := by
  let j := l.length-i-1
  have hj : j < l.length := by unfold j; omega
  refine ⟨l.take j,l.drop (j+1),l[j],?_,?_⟩
  · rw [← List.drop_eq_getElem_cons hj,List.take_append_drop]
  · rw [List.length_drop]
    unfold j
    omega

/-- On an interval without a more significant action, the same
identity occupies this position and accounts for every emission. -/
theorem Trace.sum (tr : Trace d order v op f n) (lt : i < d)
    {j : Nat} (jk : j ≤ k) (kn : k ≤ n)
    (quiet : ∀ e ∈ window f j k, e.n ≤ i) :
    ∃ (a b : List C) (x : C), order k = a ++ x::b ∧ b.length = i ∧
      ((window f j k).map (occ i)).sum ≤ v k x := by
  induction jk with
  | refl =>
    obtain ⟨a,b,x,eq,len⟩ := position (order j) (i := i) (by rwa [tr.len j kn])
    exact ⟨a,b,x,eq,len,by simp [window]⟩
  | @step k jk ih =>
    have le : j ≤ k := jk
    rw [window_snoc le] at quiet ⊢
    obtain ⟨a,b,x,eq,len,count⟩ := ih (by omega)
      (fun e he => quiet _ (List.mem_append_left _ he))
    have cap := quiet (f k) (by simp)
    rw [tr.output k kn,eq,← len] at cap
    obtain ⟨same,ok,gain⟩ := kept cap
    obtain ⟨c,perm,width⟩ := move ok a b
    rw [same] at width
    refine ⟨a,c,x,by rw [tr.permute k kn,eq,perm,same],by omega,?_⟩
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [tr.update k kn,tr.output k kn,eq,← len,act]
    rw [← len] at count
    exact Nat.le_trans (Nat.add_le_add_right count _) (gain _)

theorem Trace.safe (tr : Trace d order v op f n) (cap : ∀ j ≤ n, ∀ x, v j x ≤ h) :
    Safe d h (window f 0 n) := by
  intro i lt l m r eq quiet
  let j := l.length
  let k := j + m.length
  have len := congrArg List.length eq
  simp [window] at len
  have jk : j ≤ k := Nat.le_add_right ..
  have kn : k ≤ n := by unfold k j; omega
  have split := window_join (a := f) (Nat.zero_le j) (Nat.le_trans jk kn)
  rw [window_join jk kn] at split
  rw [List.append_assoc] at eq
  have mid := List.append_inj_right (split.symm.trans eq) (by simp [window,j])
  have same := List.append_inj_left mid (by simp [window,k])
  obtain ⟨_,_,x,_,_,small⟩ := tr.sum lt jk kn (by rwa [same])
  rw [same] at small
  exact Nat.le_trans small (cap k kn x)

theorem stream (tr : ∀ n, Trace d order v op f n) (cap : ∀ j x, v j x ≤ h) :
    StreamSafe d h f (fun _ => True) := by
  refine ⟨?_,fun _ h => False.elim (h trivial),fun n => (tr n).safe (fun i _ => cap i)⟩
  intro j
  rw [(tr (j+1)).output j (Nat.lt_succ_self _)]
  simpa only [(tr j).len j (Nat.le_refl _)] using fits (op j) (order j)

end Cost.Counter
