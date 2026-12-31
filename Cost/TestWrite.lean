import Cost.TestRead

namespace Cost.Multi.Game
open Index Index.Round Index.Factor
variable {l : Nat} {G : Game l} {t : InputTree l} {T : G.Table} {mark : G.Marks}
  {δ : Word.Ray} {n i b : Nat} {r : G.Play}

def direction (t : InputTree l) (T : G.Table) (r : G.Play) (i : Nat) :=
  G.dir (t (r.s i).1.1) (r.s i).1.2 (r.a i) (r.response T i)

theorem ray (t : InputTree l) (T : G.Table) (r : G.Play) :
    ∃ (δ : Word.Ray) (n : Nat), (∀ i, δ (n+i) = direction t T r i) ∧
      ∀ i, (∀ j < i, r.Step t T j) → Odd.pref δ (n+i) = (r.s i).1.1 := by
  let u := (r.s 0).1.1
  let δ j := if h : j < u.length then u[j] else direction t T r (j-u.length)
  have tail (i) : δ (u.length+i) = direction t T r i := by
    simp [δ,show ¬u.length+i < u.length by omega]
  refine ⟨δ,u.length,tail,?_⟩
  intro i steps
  induction i with
  | zero =>
    change Odd.pref δ u.length = u
    apply List.ext_getElem (by simp)
    intro j hj lt
    simp [δ,lt]
  | succ i ih =>
    rw [← Nat.add_assoc,Odd.pref_succ,ih (fun j hj => steps j (by omega)),tail]
    exact (congrArg (fun s : G.Side => s.1.1) (steps i (by omega)).2.2).symm

def current (r : G.Play) (i : Nat) : G.W :=
  .active (decide (i = 0)) (r.s i).1.2 (r.s i).2 (r.a i)

theorem write_step (loc : Odd.pref δ (n+i) = (r.s i).1.1)
    (dir : δ (n+i) = direction t T r i)
    (marked : G.Marked t mark (r.s 0).1) (edge : r.Step t T i) :
    allowed mark (current r i) (input t T δ (n+i)) (current r (i+1)) = true ∧
    command (current r i) (input t T δ (n+i)) = r.op t T i ∧
    paint (current r i) (input t T δ (n+i)) = r.color t T i := by
  have off : G.offered (t (r.s i).1.1) (r.s i).1.2 (r.a i)
      (T (r.s i).1.1 (r.s i).1.2 (r.s i).2 (r.a i)).1 = true := edge.2.1
  refine ⟨allowed_active.mpr ?_,?_,?_⟩
  · rw [loc,dir]
    refine ⟨fun h => ?_,edge.1,.inl ⟨off,rfl,r.a (i+1),?_⟩⟩
    · have eq := of_decide_eq_true h
      subst i
      exact marked
    · simp [current,edge.2.2,after,nextPos,answer]
  · simp only [current,input,letter,command,loc,off,↓reduceIte]
    rfl
  · simp only [current,input,letter,paint,loc]
    rfl

theorem write_end (loc : Odd.pref δ (n+i) = (r.s i).1.1)
    (marked : G.Marked t mark (r.s 0).1) (stop : r.End t i) :
    allowed mark (current r i) (input t T δ (n+i)) .done = true ∧
    command (current r i) (input t T δ (n+i)) = fun _ => .hold := by
  have no : ¬ G.offered (t (r.s i).1.1) (r.s i).1.2 (r.a i)
      (T (r.s i).1.1 (r.s i).1.2 (r.s i).2 (r.a i)).1 = true :=
    fun h => stop.2 ⟨_,h⟩
  refine ⟨allowed_active.mpr ?_,?_⟩
  · rw [loc]
    refine ⟨fun h => ?_,stop.1,.inr ⟨stop.2,rfl⟩⟩
    have eq := of_decide_eq_true h
    subst i
    exact marked
  · simp [current,input,letter,command,loc,no]


theorem delay (n : Nat) (w : Nat → G.W) (init : launch (w 0) = true)
    (step : ∀ i, allowed mark (w i) (input t T δ (n+i)) (w (i+1)) = true)
    (even : MaxEven (fun i => paint (w i) (input t T δ (n+i))))
    (cap : ∀ c i, amount (fun j => input t T δ (n+j)) w c i ≤ b) :
    (tester mark).low (input t T δ) b := by
  let q (j : Nat) : G.W := if j < n then .seek else w (j-n)
  have tail (i) : q (n+i) = w i := by simp [q,show ¬ n+i < n by omega]
  have front (j) (lt : j ≤ n) : launch (q j) = true := by
    rcases Nat.eq_or_lt_of_le lt with rfl|e
    · simpa [q] using init
    · simp [q,e,launch]
  have add (i) (hi : n ≤ i) : ∃ j, i = n+j := ⟨i-n,by omega⟩
  apply low_iff.mpr
  refine ⟨q,front 0 (Nat.zero_le _),?_,?_,?_⟩
  · intro j
    by_cases lt : j < n
    · rw [show q j = .seek by simp [q,lt]]
      exact front _ lt
    obtain ⟨i,rfl⟩ := add j (by omega)
    rw [Nat.add_assoc,tail,tail]
    exact step i
  · apply (shift n _).mpr even
    intro i
    rw [tail]
  · intro c j
    have zero (i) (le : i ≤ n) : amount (input t T δ) q c i = 0 :=
      delayed_zero (fun k hk => by simp [q,show k < n by omega]) c
    rcases Nat.le_total j n with le|ge
    · rw [zero j le]; omega
    obtain ⟨i,rfl⟩ := add j ge
    suffices eq : amount (input t T δ) q c (n+i) =
        amount (fun j => input t T δ (n+j)) w c i from eq.symm ▸ cap c i
    clear ge
    induction i with
    | zero => exact zero n (Nat.le_refl _)
    | succ i ih =>
      rw [← Nat.add_assoc]
      change (command (q (n+i)) (input t T δ (n+i)) c).apply (amount _ _ _ (n+i)) = _
      rw [tail,ih]
      rfl

theorem from_play {p : G.P} (ok : G.Marked t mark p) (h : G.Cheap t T p b) :
    ∃ δ, (tester mark).low (input t T δ) b := by
  obtain ⟨r,init,cheap⟩ := h
  obtain ⟨δ,n,dir,loc⟩ := ray t T r
  have marked : G.Marked t mark (r.s 0).1 := by rw [init]; exact ok
  have first : launch (current r 0) = true := by simp [current,init,launch]
  let x i := input t T δ (n+i)
  have read (i) (steps : ∀ j ≤ i, r.Step t T j) :=
    write_step (loc i (fun j hj => steps j (by omega))) (dir i) marked (steps i (Nat.le_refl _))
  have lift (w : Nat → G.W) (c) (i) (steps : ∀ j < i, r.Step t T j)
      (live : ∀ j < i, w j = current r j) :
      amount x w c i = r.value t T i c := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (command (w i) (input t T δ (n+i)) c).apply (amount x w c i) = _
      rw [live i (by omega),(read i (fun j hj => steps j (by omega))).2.1,
        ih (fun j hj => steps j (by omega)) (fun j hj => live j (by omega))]
      rfl
  refine ⟨δ,?_⟩
  rcases cheap with ⟨k,stop,steps,cap⟩ | ⟨steps,par,cap⟩
  · let w (i : Nat) : G.W := if i ≤ k then current r i else .done
    have live i (le : i ≤ k) : w i = current r i := by simp [w,le]
    have idle i (lt : k < i) : w i = .done := by simp [w,Nat.not_le_of_lt lt]
    have last := write_end (T := T) (loc k steps) marked stop
    refine delay n w (by rw [live 0 (Nat.zero_le _)]; exact first) ?_ ?_ ?_
    · intro i
      rcases Nat.lt_trichotomy i k with lt|eq|gt
      · rw [live i (by omega),live _ lt]
        exact (read i (fun j hj => steps j (by omega))).1
      · subst i
        rw [live _ (Nat.le_refl _),idle _ (by omega)]
        exact last.1
      · rw [idle i gt,idle _ (by omega)]
        simp [allowed]
    · have zero (i) (lt : k < i) : paint (w i) (input t T δ (n+i)) = 0 := by
        rw [idle i lt]; rfl
      exact ⟨0,rfl,fun i => ⟨i+k+1,by omega,zero _ (by omega)⟩,k+1,
        fun i hi => Nat.le_of_eq (zero i hi)⟩
    · intro c i
      have bound (j) (le : j ≤ k) : amount x w c j ≤ b := by
        rw [lift w c j (fun a ha => steps a (by omega)) (fun a ha => live a (by omega))]
        exact cap j le c
      change amount x w c i ≤ b
      rcases Nat.le_total i k with le|ge
      · exact bound i le
      induction ge with
      | refl => exact bound k (Nat.le_refl _)
      | @step i hi ih =>
        change (command (w i) (input t T δ (n+i)) c).apply (amount x w c i) ≤ b
        rcases Nat.eq_or_lt_of_le hi with eq|lt
        · subst i; rw [live k (Nat.le_refl _),last.2]; exact ih
        · rw [idle i lt]; exact ih
  · refine delay n (current r) first (fun i => (read i (fun j _ => steps j)).1) ?_ ?_
    · have eq := funext (fun i => (read i (fun j _ => steps j)).2.2)
      rwa [eq]
    · intro c i
      rw [lift _ c i (fun j _ => steps j) (fun _ _ => rfl)]
      exact cap i c

end Cost.Multi.Game
