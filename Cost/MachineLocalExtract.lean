import Cost.MachineRead
import Cost.MachineLocalStamp

/-! No invalid answer can be hidden in an unvisited branch. A local
answer yields an actual witness with a counted set inside Z. -/
namespace Cost.Machine.Shape.Answer
open Index Index.Round Index.Factor Row.Binary

variable {G : Game} (δ : Nat → Bool) (x : Nat → Record G)

def pos (i : Nat) : G.Pos := (Odd.pref δ i,(x i).q)
def act (i : Nat) : G.Move := (x i).m

variable {δ x} {t : G.Tree} {U : G.Table} {root : Fin G.states} {Z : Monadic}
  {n i : Nat}

namespace Stream
variable (valid : Stream t U root Z δ x)
include valid

theorem work (w : (x i).phase = .work) :
    Step t U (pos δ x) (act x) i ∧ (x (i+1)).phase ≠ .dead ∧
    ((x (i+1)).phase = .done ↔ Game.Marked t U (pos δ x i) (act x i)) ∧
    ((x (i+1)).hot = true → Game.action t U (pos δ x i) (act x i) ≠ .reset →
      (x i).hot = true ∧ (Game.action t U (pos δ x i) (act x i) = .pay →
        Z (pos δ x (i+1)).1)) := by
  have link := valid.2.2.1 i
  simp only [Link,w] at link
  simp only [Step,pos,act,Odd.pref_succ]
  exact link

theorem working_before (first : ∀ j, (x j).phase.success → n ≤ j)
    (lt : i < n) : (x i).phase = .work := by
  have no : ¬ (x i).phase.success := fun h => Nat.not_le_of_lt lt (first i h)
  induction i with
  | zero =>
    exact Classical.byContradiction fun diff => no ⟨diff,valid.2.1.2⟩
  | succ i ih =>
    have prev := ih (by omega) (fun h => by have := first i h; omega)
    exact Classical.byContradiction fun diff => no ⟨diff,(valid.work prev).2.1⟩

theorem before (first : ∀ j, (x j).phase.success → n ≤ j)
    (lt : i < n) (clear : (x (i+1)).phase ≠ .done) :
    Plain t U (pos δ x) (act x) i := by
  have h := valid.work (valid.working_before first lt)
  exact ⟨h.1,mt h.2.2.1.mpr clear⟩

theorem quiet (silent : (x n).phase = .quiet) (le : n ≤ i) :
    Plain t U (pos δ x) (act x) i ∧ Game.action t U (pos δ x i) (act x i) = .skip := by
  have all (j) (hj : n ≤ j) : (x j).phase = .quiet := by
    induction hj with
    | refl => exact silent
    | @step j h ih =>
      have link := valid.2.2.1 j
      simp only [Link,ih] at link
      exact link.2.2
  have link := valid.2.2.1 i
  simp only [Link,all _ le] at link
  refine ⟨⟨?_,fun h => ?_⟩,link.2.1⟩
  · simp only [Step,pos,act,Odd.pref_succ]; exact link.1
  · have eq := link.2.1.symm.trans h.1
    contradiction

theorem hot (first : ∀ j, (x j).phase.success → n ≤ j)
    (done : (x n).phase = .done) (le : i ≤ n)
    (clear : ∀ j, i ≤ j → j < n → Game.action t U (pos δ x j) (act x j) ≠ .reset) :
    (x i).hot = true := by
  induction i, le using Instruction.backward with
  | self =>
    have link := valid.2.2.1 n
    simp only [Link,done] at link
    exact link.1
  | of_succ j lt ih =>
    have next := ih (fun k jk kn => clear k (by omega) kn)
    exact ((valid.work (valid.working_before first lt)).2.2.2 next
      (clear j (Nat.le_refl _) lt)).1

end Stream

theorem local_path {P : Annotation G} (h : Local t U root Z P) :
    ∃ Y, Game.PathWitness t U ([],root) Y ∧ ∀ u, Y u → Z u := by
  obtain ⟨δ,x,v⟩ := local_stream h
  obtain ⟨n,success,first⟩ := least_nat v.2.2.2
  have init : pos δ x 0 = ([],root) := Prod.ext rfl v.1
  have earlier (i) (lt : i < n) (notDone : (x n).phase ≠ .done) :
      Plain t U (pos δ x) (act x) i := by
    apply v.before first lt
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with l|e
    · rw [v.working_before first l]; simp
    · exact (show i+1 = n from e).symm ▸ notDone
  cases phase : (x n).phase with
  | dead => exact False.elim (success.2 phase)
  | work => exact False.elim (success.1 phase)
  | stop =>
    have link := v.2.2.1 n
    simp only [Link,phase] at link
    exact ⟨Z,⟨pos δ x,act x,init,.inl ⟨n,⟨link.1,link.2.1⟩,
      fun i lt => earlier i lt (by rw [phase]; simp)⟩⟩,fun _ => id⟩
  | quiet =>
    refine ⟨Z,⟨pos δ x,act x,init,.inr (.inr ⟨?_,n,fun i hi =>
      (v.quiet phase hi).2⟩)⟩,fun _ => id⟩
    intro i
    rcases Nat.lt_or_ge i n with lt|le
    · exact earlier i lt (by rw [phase]; simp)
    · exact (v.quiet phase le).1
  | done =>
    cases n with
    | zero => exact False.elim (v.2.1.1 phase)
    | succ k =>
      have last := v.work (v.working_before first (Nat.lt_succ_self _))
      let op (j) := Game.action t U (pos δ x j) (act x j)
      let Y := fun u => ∃ i < k+1, op i = .pay ∧ u = (pos δ x (i+1)).1 ∧
        ∀ j, i < j → j < k+1 → op j ≠ .reset
      refine ⟨Y,⟨pos δ x,act x,init,.inr (.inl
        ⟨k,?_,last.1,last.2.2.1.mp phase,fun _ => Iff.rfl⟩)⟩,?_⟩
      · intro i lt
        apply v.before first (by omega)
        rw [v.working_before first (by omega)]; simp
      · rintro _ ⟨i,lt,pay,rfl,keep⟩
        have warm := v.hot first phase (i := i+1) lt keep
        have step := v.work (v.working_before first lt)
        exact (step.2.2.2 warm (by change op i ≠ .reset; rw [pay]; simp)).2 pay

theorem local_wins (b : Nat) (t : G.Tree) (root : Fin G.states) :
    Game.Wins t b ([],root) ↔
      ∀ U, Game.Valid t U → ∃ P Z, Local t U root Z P ∧ AtMost Z b := by
  rw [Game.table_set_iff]
  constructor
  · intro win U valid
    obtain ⟨Z,path,small⟩ := win U valid
    obtain ⟨P,h⟩ := path_local (Game.path_iff.mp path)
    exact ⟨P,Z,h,small⟩
  · intro h U valid
    obtain ⟨P,Z,loc,sites,le,sub⟩ := h U valid
    obtain ⟨Y,path,inc⟩ := local_path loc
    exact ⟨Y,Game.path_iff.mpr path,sites,le,fun u yes => sub u (inc u yes)⟩

end Cost.Machine.Shape.Answer
