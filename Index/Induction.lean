import Index.Section
import Index.Odd
import Index.Origins

/-! Target induction for the optimized bounds. The remaining hypothesis
assembles one table at an even maximum from the supplied section tables.
It makes no recursive assumption about smaller intervals. -/
namespace Index.Factor.Optimized

/-- At one greatest even target, with the same caps and radix as the
sections, use one slot and one lower private label. -/
def EvenAssembly : Prop :=
  ∀ {G : Game} {K d b h m : Nat} {t : Tree G},
    (G.lo + G.width) % 2 = 0 → 0 < h → 2 ≤ K → d = G.colors / 2 →
    2 * K^d + 2 ≤ b → h ≤ b → 0 < m →
    (let v := 2 * (G.states * (G.colors+1)) * h
     v + h + v + 2 ≤ K) →
    HitGame.Section.Tables t b h m K d →
    ∃ (init : Pos G → Fin (slots (G.states * (G.colors+1)) * m))
      (T : Table G (slots (G.states * (G.colors+1)) * m)), Legal t T ∧
        ∀ x, ¬EveWins t x b → Spoils t T (init x) x h

theorem states_shift (q c i : Nat) :
    states q c (i+1) = states (q*(c+1)) c i := by
  simp only [states,Nat.pow_succ',Nat.mul_assoc]

/-- Factor the product at the first state augmentation. -/
theorem labels_shift (q c i : Nat) :
    labels q c (i+1) = slots (q*(c+1)) * labels (q*(c+1)) c i := by
  induction i with
  | zero => simp [labels,states]
  | succ i ih =>
    rw [labels,states_shift,ih,labels,Nat.mul_left_comm]

theorem labels_pos {q : Nat} (hq : 0 < q) (c i : Nat) :
    0 < labels q c i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    have hn : 0 < states q c (i+1) := Nat.mul_pos hq (Nat.pow_pos (by omega))
    have := Nat.one_lt_two_pow (Nat.ne_of_gt hn)
    exact Nat.mul_pos (Nat.mul_pos hn (by omega)) ih

variable {G : Game}

/-- Count only labels strictly below the maximum. This gives zero
on a singleton, even though `Game` has no empty interval. -/
private def prior (G : Game) :=
  ((List.range G.width).filter (fun i => (G.lo+i)%2 == 0)).length

private theorem target_even (even : (G.lo+G.width)%2 = 0) :
    targetSize G = prior G + 1 := by
  simp [targetSize,evens,List.range_succ,prior,even]

private theorem target_section (width : 0 < G.width) :
    targetSize (HitGame.Section.game G) = prior G := by
  change ((List.range (G.width-1+1)).filter (fun i => (G.lo+i)%2 == 0)).length = _
  rw [Nat.sub_add_cancel width]
  rfl

private abbrev goal (G : Game) :=
  WithInit G (labels G.states G.colors (targetSize G)) (bound G).corr

private theorem no_states (zero : G.states = 0) : goal G := by
  intro t h
  have empty (x : Pos G) : False := by
    have := x.2.isLt
    omega
  exact ⟨fun x => False.elim (empty x),fun _ _ _ => none,
    fun x => False.elim (empty x),fun x => False.elim (empty x)⟩

/-- The extra state coordinate is already accounted for when the
first slot factor is removed. In particular the correction inside a
section is exactly the original correction. -/
private theorem even_step (assemble : EvenAssembly) (pos : 0 < G.states)
    (even : (G.lo+G.width)%2 = 0)
    (ih : 0 < G.width → goal (HitGame.Section.game G)) : goal G := by
  let n := G.states * (G.colors+1)
  let N := states n G.colors (prior G)
  let m := labels n G.colors (prior G)
  let d := G.colors / 2
  have hm : 0 < m := labels_pos (Nat.mul_pos pos (by omega)) _ _
  unfold goal bound
  simp only [target_even even,states_shift,labels_shift]
  intro t h
  let K := radix N h
  let b := correction N d h
  let H := max 1 h
  have tables : Nonempty (HitGame.Section.Tables t b H m K d) := by
    apply HitGame.Section.obtain_tables even (fun _ => hm)
    intro width
    have lower := ih width
    unfold goal bound at lower
    simp only [target_section width] at lower
    exact fun s => lower s h
  obtain ⟨T⟩ := tables
  have space : 2 * n * H + H + 2 * n * H + 2 ≤ K := by
    have r := room (q := G.states) (c := G.colors) (i := 1)
      (t := prior G + 1) (by omega) h
    rw [states_shift G.states G.colors (prior G)] at r
    simpa only [states,Nat.pow_one] using! r
  exact assemble (h := H) (K := K) (m := m) (b := b) (d := d)
    even (by unfold H; omega) (by omega) rfl
    (Nat.le_max_right _ _) (Nat.le_max_left _ _) hm space T

/-- All instances of the section-wise simultaneous spoiling statement
follow from the single even assembly step. The width decreases also
when the removal leaves the number of even labels unchanged. -/
theorem of_even_assembly (assemble : EvenAssembly) : SectionSpoiling := by
  suffices all : ∀ w, ∀ G : Game, G.width = w → goal G from fun G => all G.width G rfl
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro G width
    by_cases zero : G.states = 0
    · exact no_states zero
    by_cases even : (G.lo + G.width) % 2 = 0
    · apply even_step assemble (by omega) even
      intro hw
      apply ih _ _ _ rfl
      change G.width - 1 < w
      omega
    · apply Odd.optimized (by omega)
      intro D _ _ _ smaller
      exact ih D.width (by omega) D rfl

end Index.Factor.Optimized
