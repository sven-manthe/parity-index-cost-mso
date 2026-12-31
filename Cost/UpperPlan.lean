import Cost.Row
import Cost.UpperRecurrence

namespace Cost.Upper
open Row Index.Round
variable {α : Type} {T : Tree α}

theorem effective_positive {r e d} (valid : Valid T r e) (eff : Effective T r e d) :
    1 ≤ d := by
  cases h : e.yes <;> simp [Effective,h] at eff
  · have := valid.2 h
    omega
  · exact eff.1

theorem effective_bound {r e d} (eff : Effective T r e d) : d ≤ e.slot+1 := by
  cases h : e.yes <;> simp [Effective,h] at eff
  · omega
  · rcases eff.2.1 with h | ⟨hl,_,hd⟩ <;> omega

theorem effective_unique {r e d d'} (h : Effective T r e d)
    (h' : Effective T r e d') : d = d' := by
  cases y : e.yes <;> simp [Effective,y] at h h'
  · omega
  · apply Nat.le_antisymm
    · rcases h.2.1 with he | ⟨hs,hf,hd⟩
      · omega
      · have := h'.2.2 (d-2) hs hf
        omega
    · rcases h'.2.1 with he | ⟨hs,hf,hd⟩
      · omega
      · have := h.2.2 (d'-2) hs hf
        omega

theorem effective_exists (r : Addr) (e : Mark) : ∃ d, Effective T r e d := by
  cases y : e.yes
  · exact ⟨e.slot,by simp [Effective,y]⟩
  · by_cases h : ∃ j < e.slot, T.flag r j = false
    · have h' : ∃ j, j < e.slot ∧ T.flag r j = false := h
      obtain ⟨j,⟨hs,hf⟩,maximal⟩ := greatest_nat h' (b := e.slot)
        (fun i hi => by have := hi.1; omega)
      refine ⟨j+2,?_⟩
      simp only [Effective,y,↓reduceIte]
      refine ⟨by omega,.inr ⟨by omega,by simpa using hf,by omega⟩,?_⟩
      intro i hi hflag
      have := maximal i ⟨hi,hflag⟩
      omega
    · refine ⟨1,?_⟩
      simp only [Effective,y,↓reduceIte]
      exact ⟨by omega,.inl True.intro,fun j hj hflag => False.elim (h ⟨j,hj,hflag⟩)⟩

/-- A plan commits to one column and a route of admissible main marks.
A finite plan stops testing at its short final row. An infinite plan has
recurrent mismatch edges or Yes marks at its own mode. -/
structure Plan (T : Tree α) (m : Nat) (r : Addr) where
  column : Nat
  col_bound : column+2 ≤ m
  row : Nat → Addr
  edge : Nat → Mark
  finish : Option Nat
  start : row 0 = r
  live : Live T r
  steps : ∀ i, (∀ n, finish = some n → i < n) →
    row (i+1) = row i ++ [edge i] ∧ Valid T (row i) (edge i) ∧
    ¬ T.stop (row i) (edge i) ∧ ∃ d, Effective T (row i) (edge i) d ∧ column+2 ≤ d
  outcome :
    (∃ n, finish = some n ∧ column = 0 ∧ T.len (row n) ≤ m) ∨
    (finish = none ∧ Often (fun i =>
       ((edge i).yes = true ∧ Effective T (row i) (edge i) (column+2)) ∨
       T.top (row i) column ≠ T.bot (row (i+1)) column))

namespace Plan
variable {m : Nat} {r : Addr} (P : Plan T m r)

def choice : Choice := if P.finish = some 0 then .length else .test P.column (P.edge 0)

theorem length_short (h : P.choice = .length) : T.len r ≤ m := by
  have hf : P.finish = some 0 := by
    by_cases h0 : P.finish = some 0
    · exact h0
    · simp [choice,h0] at h
  rcases P.outcome with ⟨n,hn,_,hs⟩ | ⟨hn,_⟩
  · have e : n = 0 := Option.some.inj (hn.symm.trans hf)
    rwa [e,P.start] at hs
  · simp [hf] at hn

theorem test_data {p e} (h : P.choice = .test p e) :
    P.column = p ∧ P.edge 0 = e ∧ P.row 1 = r ++ [e] ∧
    Valid T r e ∧ ¬ T.stop r e ∧ ∃ d, Effective T r e d ∧ p+2 ≤ d := by
  have hf : P.finish ≠ some 0 := by
    intro he
    simp [choice,he] at h
  have hs := P.steps 0 (fun n hn => by
    cases n with
    | zero => exact False.elim (hf hn)
    | succ n => omega)
  simp [choice,hf] at h
  rw [P.start,h.1,h.2] at hs
  exact ⟨h.1,h.2,hs⟩

/-- Taking the main edge retains the entire remaining commitment. -/
def tail {p e} (h : P.choice = .test p e) : Plan T m (r ++ [e]) where
  column := P.column
  col_bound := P.col_bound
  row i := P.row (i+1)
  edge i := P.edge (i+1)
  finish := P.finish.map (· - 1)
  start := (P.test_data h).2.2.1
  live := Live.next P.live (P.test_data h).2.2.2.1 (P.test_data h).2.2.2.2.1
  steps i hi := P.steps (i+1) (fun n hn => by
    have := hi (n-1) (by simp [hn])
    omega)
  outcome := by
    rcases P.outcome with ⟨n,hn,hp,hs⟩ | ⟨hn,ho⟩
    · have hnpos : 0 < n := by
        cases n with
        | zero => simp [choice,hn] at h
        | succ n => omega
      exact .inl ⟨n-1,by simp [hn],hp,by simpa [show n-1+1 = n by omega] using hs⟩
    · refine .inr ⟨by simp [hn],?_⟩
      intro j
      obtain ⟨i,hi,he⟩ := ho (j+1)
      exact ⟨i-1,by omega,by simpa [show i-1+1 = i by omega] using he⟩

end Plan

theorem plans_exist {k : Nat} (hk : 1 ≤ k) (guard : Guard T) (mismatch : Mismatches T k)
    {r : Addr} (live : Live T r) : Nonempty (Plan T (k+1) r) := by
  let row : Nat → Addr := Nat.rec r (fun _ q => q ++ [⟨false,T.len q-1⟩])
  let edge (i : Nat) : Mark := ⟨false,T.len (row i)-1⟩
  have step (i : Nat) : row (i+1) = row i ++ [edge i] := rfl
  have long (i) (hl : Live T (row i)) (h : k+1 < T.len (row i)) :
      Valid T (row i) (edge i) ∧ ¬ T.stop (row i) (edge i) ∧
      Effective T (row i) (edge i) (T.len (row i)-1) := by
    have hv : Valid T (row i) (edge i) :=
      ⟨by dsimp [edge]; omega,fun _ => by dsimp [edge]; omega⟩
    refine ⟨hv,?_ ,by simp [Effective,edge]⟩
    intro hs
    have he := (guard.stop _ _ hl hv hs).1
    simp [edge] at he
  have liveBefore (n) (hn : ∀ i < n, k+1 < T.len (row i)) : Live T (row n) := by
    induction n with
    | zero => exact live
    | succ n ih =>
      have l := ih (fun i hi => hn i (by omega))
      have h := long n l (hn n (by omega))
      exact Live.next l h.1 h.2.1
  by_cases short : ∃ n, T.len (row n) ≤ k+1
  · obtain ⟨n,hn,least⟩ := least_nat short
    have longer (i) (hi : i < n) : k+1 < T.len (row i) := by
      exact Nat.lt_of_not_ge (fun hs => Nat.not_le_of_lt hi (least i hs))
    refine ⟨{ column := 0, col_bound := by omega, row := row, edge := edge,
              finish := some n, start := rfl, live := live,
              steps := ?_, outcome := .inl ⟨n,rfl,rfl,hn⟩ }⟩
    intro i hi
    have hl := longer i (hi n rfl)
    have h := long i (liveBefore i (fun j hj => longer j (by have := hi n rfl; omega))) hl
    exact ⟨step i,h.1,h.2.1,_,h.2.2,by omega⟩
  · have longer (i) : k+1 < T.len (row i) := Nat.lt_of_not_ge (fun h => short ⟨i,h⟩)
    have all_live (i) := liveBefore i (fun j _ => longer j)
    obtain ⟨p,hp,ho⟩ := often_bounded_exists (mismatch row all_live longer step)
    refine ⟨{ column := p, col_bound := by omega, row := row, edge := edge,
              finish := none, start := rfl, live := live, steps := ?_, outcome := ?_ }⟩
    · intro i _
      have hl := longer i
      have h := long i (all_live i) hl
      exact ⟨step i,h.1,h.2.1,_,h.2.2,by omega⟩
    · exact .inr ⟨rfl,fun j => by
        obtain ⟨i,hi,he⟩ := ho j
        exact ⟨i,hi,.inr he⟩⟩

end Cost.Upper
