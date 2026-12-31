import Index.Pair.Game
import Index.Lineage

/-! A single positional response works from all losing vertices. -/
namespace Index.Pair.Game
open Ranks Round
variable {G : Game} {E : G.Exit} {L : Region G.V} {m : Bool → Nat}

theorem Defense.disjoint (D : G.Defense E L) (v : G.V) (a : L v) : ¬ G.win E v := by
  rintro ⟨P,s,rfl⟩
  let d (s : P.S) := D.reply (P.pos s) (P.play s)
  let t (i : Nat) : P.S := Nat.rec s (fun _ q => P.update q (d q)) i
  have step (i : Nat) : t (i+1) = P.update (t i) (d (t i)) := rfl
  have go (q : P.S) (h : L (P.pos q)) : ¬E.stop (P.pos q) (P.play q) (d q) :=
    fun e => D.done _ _ h (P.legal _) e (P.done _ _ e)
  have live (i : Nat) : L (P.pos (t i)) := by
    induction i with
    | zero => exact a
    | succ i ih =>
      rw [step,P.step _ _ (go _ ih)]
      exact D.step _ _ ih (P.legal _) (go _ ih)
  exact D.inf (fun i => P.pos (t i)) (fun i => P.play (t i)) a
    (fun _ => P.legal _) (fun i => go _ (live i)) (fun i => P.step _ _ (go _ (live i)))
    (P.inf t (fun i => d (t i)) (fun i => go _ (live i)) step)

theorem Defense.covers (D : G.Defense E L) (incl : ∀ v, ¬L v → G.win E v) :
    G.Solved E := by
  have e : L = (fun v => ¬G.win E v) :=
    funext fun v => propext ⟨D.disjoint v,fun h => Classical.byContradiction (fun n => h (incl v n))⟩
  rw [e] at D
  exact ⟨D⟩

theorem fair_suffix {v : Nat → G.V} (fair : G.fair v) (n : Nat) :
    G.fair (fun i => v (n+i)) := by
  intro j
  obtain ⟨d,even,o,b,le⟩ := fair j
  refine ⟨d,even,?_,b,fun i hi => le (n+i) (by omega)⟩
  intro i
  obtain ⟨t,ge,h⟩ := o (n+i)
  refine ⟨t-n,by omega,?_⟩
  simpa only [Nat.add_sub_of_le (show n ≤ t by omega)] using h

theorem win_mono (G : Game) (E : G.Exit) (m : Bool → Nat) (i : Bool)
    {Z Z' : Region G.V} (sub : Sub Z Z') :
    Sub (G.win (G.cut E m i Z)) (G.win (G.cut E m i Z')) := by
  rintro _ ⟨P,s,rfl⟩
  let P' : G.Plan (G.cut E m i Z') := { P with
    done := fun s d e => ⟨(P.done s d e).1,fun h => sub _ ((P.done s d e).2 h)⟩ }
  exact ⟨P',s,rfl⟩


theorem all_stops (stop : ∀ v u d, G.legal v u → E.stop v u d) :
    G.Solved E := by
  have f (v : G.V) (u : G.U) : ∃ d, ¬G.win E v → G.legal v u → ¬E.ok v u d := by
    by_cases ok : ∀ d, E.ok v u d
    · refine ⟨G.defaultD,fun lose leg _ => lose ?_⟩
      let P : G.Plan E := {
        S := Unit
        pos := fun _ => v
        play := fun _ => u
        update := fun _ _ => ()
        legal := fun _ => leg
        done := fun _ d _ => ok d
        step := fun _ d h => (h (stop v u d leg)).elim
        inf := fun _ d h _ => (h 0 (stop v u (d 0) leg)).elim }
      exact ⟨P,(),rfl⟩
    simp at ok
    obtain ⟨d,h⟩ := ok
    exact ⟨d,fun _ _ => h⟩
  exact ⟨⟨fun v u => (f v u).choose,
    fun v u l w _ => (f v u).choose_spec l w,
    fun v u _ w h => (h (stop v u _ w)).elim,
    fun v u _ w h _ => (h 0 (stop _ _ _ (w 0))).elim⟩⟩


theorem odd_defense (bd : G.bounded E m) (i : Bool) (odd : m i % 2 = 0)
    (Z : Region G.V) (eq : Z = G.win (G.cut E m i Z))
    (sol : G.Solved (G.cut E m i Z)) :
    Nonempty (G.Defense E (fun v => ¬ Z v)) := by
  obtain ⟨D⟩ := sol
  rw [← eq] at D
  have step (v u) (l : ¬Z v) (leg : G.legal v u) (live : ¬ E.stop v u (D.reply v u)) :
      ¬ Z (G.next v u (D.reply v u)) := by
    by_cases ht : G.pr i v + 1 = m i
    · exact fun h => D.done v u l leg (.inr ht) ⟨fun e => (live e).elim,fun _ => h⟩
    exact D.step _ _ l leg (fun h => h.elim live ht)
  refine ⟨⟨D.reply,?_,step,?_⟩⟩
  · intro v u l leg stop ok
    exact D.done v u l leg (.inl stop) ⟨fun _ => ok,fun h => (h stop).elim⟩
  intro v u start leg live next fair
  have l (n : Nat) : ¬Z (v n) := by
    induction n with
    | zero => exact start
    | succ n ih => rw [next]; exact step _ _ ih (leg _) (live _)
  obtain ⟨e,even,o,N,le⟩ := fair i
  obtain ⟨j,_,hj⟩ := o 0
  have lt := bd _ _ _ (leg j) (live j) i
  have miss (n : Nat) : ¬(G.cut E m i Z).stop (v (N+n)) (u (N+n))
      (D.reply (v (N+n)) (u (N+n))) := by
    rintro (stop|high)
    · exact live _ stop
    have small := le (N+n) (by omega)
    dsimp only at hj small
    change G.pr i (v (N+n)) + 1 = m i at high
    omega
  exact D.inf (fun n => v (N+n)) (fun n => u (N+n)) (l N) (fun n => leg _)
    miss (fun n => next (N+n)) (fair_suffix fair N)
end Index.Pair.Game
