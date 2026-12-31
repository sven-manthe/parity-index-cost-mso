import Index.Pair.Defense
import Index.Pair.Glue

/-! When both maxima are even, losing regions may overlap. At its
own entry stage each vertex uses the first losing component. Along
a play these stages eventually stabilize, then the component does. -/
namespace Index.Pair.Game
open Ranks Round

variable (G : Game) (E : G.Exit) (m : Bool → Nat)

def loseAt (Z : Region G.V) (i : Bool) (v : G.V) : Prop :=
  ¬G.win (G.cut E m i (fun x => ¬Z x)) v

def losses (Z : Region G.V) (v : G.V) := ∃ i, G.loseAt E m Z i v

theorem losses_mono : Mono (G.losses E m) := by
  rintro a b sub v ⟨i,h⟩
  exact ⟨i,fun w => h (G.win_mono E m i (Z := fun x => ¬b x) (Z' := fun x => ¬a x) (fun x n ha => n (sub x ha)) v w)⟩

namespace Even
variable {G E m}
local notation "F" => G.losses E m

theorem build (rec : ∀ i Z, G.Solved (G.cut E m i Z)) :
    Nonempty (G.Defense E (ranked F)) := by
  classical
  have mono := G.losses_mono E m
  let D (z : Region G.V) (i : Bool) := Classical.choice (rec i (fun x => ¬z x))
  let pick (v : G.V) := if G.loseAt E m (rank F v) false v then false else true
  let reply (v : G.V) := (D (rank F v) (pick v)).reply v
  have picked (v) (l : ranked F v) : G.loseAt E m (rank F v) (pick v) v := by
    obtain ⟨i,hi⟩ := enters mono l
    unfold pick
    split
    · assumption
    · cases i <;> first | contradiction | exact hi
  have step (v u) (l : ranked F v) (leg : G.legal v u) (live : ¬ E.stop v u (reply v u)) :
      let y := G.next v u (reply v u)
      ranked F y ∧
        ((rank F y = rank F v ∧ G.loseAt E m (rank F v) (pick v) y ∧
          G.pr (pick v) v + 1 ≠ m (pick v)) ∨ Earlier F (rank F y) (rank F v)) := by
    let y := G.next v u (reply v u)
    let d := D (rank F v) (pick v)
    by_cases hit : G.pr (pick v) v + 1 = m (pick v)
    · have h : rank F v y := by
        apply Classical.byContradiction
        intro notin
        exact d.done v u (picked v l) leg (.inr hit)
          ⟨fun e => (live e).elim,fun _ => notin⟩
      have ⟨hy,earlier⟩ := before_section mono rank_stage h
      exact ⟨hy,.inr earlier⟩
    have lost : G.loseAt E m (rank F v) (pick v) y :=
      d.step _ _ (picked v l) leg (fun h => h.elim live hit)
    have ⟨hy,ord⟩ := in_section mono (rank_stage (x := v)) (show F (rank F v) y from ⟨_,lost⟩)
    exact ⟨hy,ord.imp (fun e => ⟨e,lost,hit⟩) id⟩
  refine ⟨⟨reply,?_,fun v u l leg live => (step v u l leg live).1,?_⟩⟩
  · intro v u l leg stop ok
    exact (D _ _).done v u (picked v l) leg (.inl stop)
      ⟨fun _ => ok,fun h => (h stop).elim⟩
  intro v u start leg live next fair
  have rankedAll (n : Nat) : ranked F (v n) := by
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [next]
      exact (step _ _ ih (leg _) (live _)).1
  have ord (n : Nat) := (step (v n) (u n) (rankedAll n) (leg n) (live n)).2
  have move (n : Nat) :
      (rank F (v (n+1)) = rank F (v n) ∧ G.loseAt E m (rank F (v n)) (pick (v n)) (v (n+1)) ∧
        G.pr (pick (v n)) (v n) + 1 ≠ m (pick (v n))) ∨ Earlier F (rank F (v (n+1))) (rank F (v n)) := by
    rw [next]
    exact ord n
  obtain ⟨b,_,tail⟩ := Selection.rank_tail (Ranks.wellFounded mono)
    (fun n => rank F (v n)) 0 (fun n _ => (move n).imp And.left id)
  have st (n) (hn : b ≤ n) := (move n).resolve_right (tail n hn).2
  have same : ∃ t ≥ b, ∀ n ≥ t, pick (v n) = pick (v t) := by
    by_cases a : ∃ t ≥ b, pick (v t) = false
    · obtain ⟨t,tb,ht⟩ := a
      refine ⟨t,tb,?_⟩
      intro n hn
      induction hn with
      | refl => rfl
      | @step n le ih =>
        have ⟨e,l,_⟩ := st n (Nat.le_trans tb le)
        rw [ih,ht] at l
        rw [ht]
        unfold pick
        rw [e,ite_eq_left l]
    refine ⟨b,Nat.le_refl _,fun n hn => ?_⟩
    have eq (j) (jb : b ≤ j) : pick (v j) = true :=
      by cases e : pick (v j) <;> first | rfl | exact False.elim (a ⟨_,jb,e⟩)
    rw [eq n hn,eq b (Nat.le_refl _)]
  obtain ⟨t,tb,same⟩ := same
  let d := D (rank F (v t)) (pick (v t))
  have agree (j) (jt : t ≤ j) :
      d.reply (v j) (u j) = reply (v j) (u j) := by
    unfold reply d
    rw [same j jt,(tail j (by omega)).1,(tail t tb).1]
  apply d.inf (fun n => v (t+n)) (fun n => u (t+n)) (picked _ (rankedAll t))
    (fun n => leg _) _ _ (fair_suffix fair t)
  · intro n
    rw [agree _ (by omega)]
    obtain ⟨_,_,miss⟩ := st (t+n) (by omega)
    rw [same _ (by omega)] at miss
    exact fun h => h.elim (live _) miss
  · intro n
    rw [agree _ (by omega)]
    exact next (t+n)

end Even
end Index.Pair.Game
