import Index.Dispatch
import Index.OddSplice

/-! Read back the memory and actual replies of a table from a completed
history. The same reconstruction on every prefix gives coherent memory on
an infinite play, including when several replies have the same destination. -/
namespace Index.Factor.Run

open Odd (pref pref_add pref_succ unsnoc)

variable {G : Game} {m h : Nat} {t : Tree G} {T : Table G m}
    {x₀ x y : Pos G} {i₀ i j : Fin m} {w : History G} {z : Step G}
    {π : Nat → Step G}

/-- A completed step z with incoming memory i and resulting position y
and memory j. No assumptions on the table at other entries are needed. -/
structure Edge (t : Tree G) (T : Table G m) (z : Step G) (i : Fin m)
    (y : Pos G) (j : Fin m) : Prop where
  enabled : Factor.enabled t z.1 z.2.1
  listed : Factor.listed t z.1 z.2.1 z.2.2
  dest : nextPos t z.1 z.2.1 z.2.2 = y
  answer : T z.1 i z.2.1 = some (z.2.2,j)

theorem Edge.extend (e : Edge t T z i y j) (p : follows t T x₀ i₀ w z.1 i) :
    follows t T x₀ i₀ (w ++ [z]) y j := by
  rw [← e.dest]
  exact .extend p e.enabled trivial e.listed e.answer

/-- On unreachable histories the returned pair has no significance. -/
def replay (t : Tree G) (T : Table G m) (x₀ : Pos G) (i₀ : Fin m) (w : History G) :=
  w.foldl (fun (p : Pos G × Fin m) z =>
    (nextPos t z.1 z.2.1 z.2.2, ((T z.1 p.2 z.2.1).map Prod.snd).getD p.2)) (x₀,i₀)

theorem replay_eq (p : follows t T x₀ i₀ w x i) : replay t T x₀ i₀ w = (x,i) := by
  induction p with
  | start => rfl
  | @extend w x i a r j _ _ _ _ ans ih =>
    change T x i a = some (r,j) at ans
    unfold replay at ih ⊢
    rw [List.foldl_append,ih]
    simp [ans]

/-- Every realized final step agrees with the reconstructed pair just
before it and with the reconstructed result. -/
private theorem last (p : follows t T x₀ i₀ (w ++ [z]) y j) :
    let a := replay t T x₀ i₀ w
    let b := replay t T x₀ i₀ (w ++ [z])
    z.1 = a.1 ∧ Edge t T z a.2 b.1 b.2 := by
  obtain ⟨i,prev,en,_,hr,ans,dest⟩ := unsnoc p
  dsimp only
  rw [replay_eq prev,replay_eq p]
  exact ⟨rfl,en,hr,dest.symm,ans⟩

theorem take (p : follows t T x₀ i₀ w x i) (n : Nat) :
    ∃ y j, follows t T x₀ i₀ (w.take n) y j := by
  induction p with
  | start => rw [List.take_nil]; exact ⟨_,_,.start⟩
  | @extend w x i a r j prev en ok hr ans ih =>
    by_cases hn : n ≤ w.length
    · rwa [List.take_append_of_le_length hn]
    rw [List.take_of_length_le (by simp; omega)]
    exact ⟨_,j,.extend prev en ok hr ans⟩

/-- A finite realisation has one memory and one position per cut, with
its specified endpoints. The functions are only used through length w.
For an empty history the two endpoints have to coincide. -/
theorem finite_iff :
    follows t T x₀ i₀ w x i ↔
      ∃ (pos : Nat → Pos G) (mem : Nat → Fin m),
        pos 0 = x₀ ∧ mem 0 = i₀ ∧ pos w.length = x ∧ mem w.length = i ∧
        ∀ n (hn : n < w.length),
          w[n].1 = pos n ∧ Edge t T w[n] (mem n) (pos (n+1)) (mem (n+1)) := by
  constructor
  · intro p
    let f := fun n => replay t T x₀ i₀ (w.take n)
    refine ⟨fun n => (f n).1,fun n => (f n).2,?_,?_,?_,?_,?_⟩
    · simp [f,replay]
    · simp [f,replay]
    · simp [f,replay_eq p]
    · simp [f,replay_eq p]
    · intro n hn
      obtain ⟨y,j,q⟩ := take p (n+1)
      rw [List.take_succ_eq_append_getElem hn] at q
      simpa only [f,List.take_succ_eq_append_getElem hn] using last q
  · rintro ⟨pos,mem,xinit,iinit,xend,iend,edges⟩
    have path (n : Nat) (le : n ≤ w.length) :
        follows t T x₀ i₀ (w.take n) (pos n) (mem n) := by
      induction n with
      | zero =>
        rw [xinit,iinit,List.take_zero]
        exact .start
      | succ n ih =>
        obtain ⟨eq,e⟩ := edges n le
        rw [List.take_succ_eq_append_getElem le]
        apply e.extend
        rw [eq]
        exact ih (by omega)
    simpa only [xend,iend,List.take_length] using path w.length (Nat.le_refl _)

/-- The table is read at the pre-step position and memory. -/
abbrev Edges (t : Tree G) (T : Table G m) (π : Nat → Step G)
    (mem : Nat → Fin m) :=
  ∀ n, Edge t T (π n) (mem n) (π (n+1)).1 (mem (n+1))

variable {mem : Nat → Fin m}

/-- Recover every prescribed endpoint, including its memory, from the
local conditions. -/
theorem Edges.follows_pref (edges : Edges t T π mem) (n : Nat) :
    follows t T (π 0).1 (mem 0) (pref π n) (π n).1 (mem n) := by
  induction n with
  | zero => exact .start
  | succ n ih =>
    rw [pref_succ]
    exact (edges n).extend ih

theorem Edges.infinite (edges : Edges t T π mem) :
    Infinite (follows t T (π 0).1 (mem 0)) π :=
  fun n => ⟨_,_,edges.follows_pref n⟩

/-- Prefix reachability suffices to reconstruct a single coherent
memory sequence. The reconstruction uses no legality hypothesis beyond
the actual steps. -/
theorem infinite_iff :
    Infinite (follows t T x₀ i₀) π ↔
      ∃ mem : Nat → Fin m, mem 0 = i₀ ∧ (π 0).1 = x₀ ∧ Edges t T π mem := by
  constructor
  · intro inf
    let f := fun n => replay t T x₀ i₀ (pref π n)
    have step (n : Nat) :
        (π n).1 = (f n).1 ∧ Edge t T (π n) (f n).2 (f (n+1)).1 (f (n+1)).2 := by
      obtain ⟨y,j,p⟩ := inf (n+1)
      change follows _ _ _ _ (pref π (n+1)) _ _ at p
      rw [pref_succ] at p
      simpa only [f,pref_succ] using last p
    refine ⟨fun n => (f n).2,rfl,(step 0).1,fun n => ?_⟩
    rw [(step (n+1)).1]
    exact (step n).2
  · rintro ⟨mem,init,start,edges⟩
    rw [← init,← start]
    exact edges.infinite

/-- Cutting a path keeps its actual memory at the new start. -/
theorem Edges.tail (edges : Edges t T π mem) (k : Nat) :
    Edges t T (fun n => π (k+n)) (fun n => mem (k+n)) :=
  fun n => edges (k+n)

theorem Edges.infinite_tail (edges : Edges t T π mem) (k : Nat) :
    Infinite (follows t T (π k).1 (mem k)) (fun n => π (k+n)) :=
  (edges.tail k).infinite

theorem safe_tail (safe : ∀ n, Safe t h (pref π n)) (k : Nat) :
    ∀ n, Safe t h (pref (fun j => π (k+j)) n) := by
  intro n
  have full := safe (k+n)
  rw [pref_add] at full
  exact full.tail

/-- Both winning tests pass to any suffix without changing the cap. -/
theorem winning_tail (safe : ∀ n, Safe t h (pref π n)) (par : Parity π) (k : Nat) :
    (∀ n, Safe t h (pref (fun j => π (k+j)) n)) ∧ Parity (fun j => π (k+j)) :=
  ⟨safe_tail safe k,Odd.parity_tail par k⟩

end Index.Factor.Run
