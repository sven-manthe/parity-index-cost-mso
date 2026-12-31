import Cost.PrefixLast
import Index.CostMachines

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l d r : Nat} {A : Aut l} {V : Type} {visible : Fin l → V} {t : InputTree l}

noncomputable def markOp (event mark : Nat → Prop) (i : Nat) : BOp := by
  classical
  exact if mark (i+1) then .clear else if event (i+1) then .incrementCheck else .hold

open Classical in
private theorem score_succ (event : Nat → Prop) (i : Nat) :
    tally event 0 (i+1+1) = tally event 0 (i+1) + (if event (i+1) then 1 else 0) := by
  classical
  rw [tally_add _ (Nat.zero_le (i+1)) (Nat.le_succ (i+1))]
  by_cases e : event (i+1)
  · simp [e,tally_one _ _ e]
  · have zero := tally_zero (P := event) (a := i+1) (b := i+1+1)
      (fun j lo hi => by rw [show j=i+1 by omega]; exact e)
    simp [e,zero]

open Classical in
noncomputable def periodic (event : Addr → Prop) (a : Nat) (u : Addr) :=
  event u ∧ tally (fun j => event (u.take j)) 0 (u.length+1) % a = 0

theorem periodic_along {event : Addr → Prop} {a : Nat} {δ : Word.Ray} {i : Nat} :
    periodic event a (pref δ i) ↔
      event (pref δ i) ∧ tally (fun j => event (pref δ j)) 0 (i+1) % a = 0 := by
  have eq : tally (fun j => event ((pref δ i).take j)) 0 (i+1) =
      tally (fun j => event (pref δ j)) 0 (i+1) := by
    apply tally_congr
    intro j _ hi
    have := List.prefix_iff_eq_take.mp (Interval.pref_prefix δ (i := j) (j := i) (by omega))
    simpa only [show (pref δ j).length = j by simp] using Iff.of_eq (congrArg event this.symm)
  simp only [periodic,show (pref δ i).length = i by simp,eq]

theorem periodic_sparse {event : Addr → Prop} {a : Nat} (δ : Word.Ray) :
    Sparse a (fun j => event (pref δ j)) (fun j => periodic event a (pref δ j)) := by
  refine ⟨fun i h => (periodic_along.mp h).1,?_⟩
  intro u v uv mu mv
  let e j := event (pref δ j)
  have total := tally_add e (Nat.zero_le (u+1)) (show u+1 ≤ v+1 by omega)
  have residue := Nat.dvd_sub (Nat.dvd_iff_mod_eq_zero.mpr (periodic_along.mp mv).2)
    (Nat.dvd_iff_mod_eq_zero.mpr (periodic_along.mp mu).2)
  change a ∣ tally e 0 (v+1) - tally e 0 (u+1) at residue
  have lower := tally_mono (P := e) (Q := e) (a := v) (b := v+1) (c := u+1) (d := v+1)
    (fun j lo hi s => ⟨by omega,hi,s⟩)
  rw [tally_one _ _ (periodic_along.mp mv).1] at lower
  change a ≤ tally e (u+1) (v+1)
  exact Nat.le_of_dvd (show 0 < tally e (u+1) (v+1) from lower)
    (by rw [total,Nat.add_sub_cancel_left] at residue; exact residue)

theorem periodic_counter {event : Addr → Prop} {a : Nat} (pos : 0 < a) (root : ¬ event [])
    (δ : Word.Ray) (i : Nat) :
    bCount (markOp (fun j => event (pref δ j)) (fun j => periodic event a (pref δ j))) i =
      tally (fun j => event (pref δ j)) 0 (i+1) % a := by
  classical
  let e j := event (pref δ j)
  induction i with
  | zero =>
    have zero := tally_zero (P := e) (a := 0) (b := 1) (fun j _ h => by
      have eq : j = 0 := by omega
      simpa [e,eq,pref] using root)
    simp [bCount,zero,e] at *
  | succ i ih =>
    have step := score_succ e i
    change (markOp e (fun j => periodic event a (pref δ j)) i).apply
        (bCount (markOp e (fun j => periodic event a (pref δ j))) i) =
      tally e 0 (i+1+1) % a
    have mark : periodic event a (pref δ (i+1)) ↔ e (i+1) ∧ tally e 0 (i+1+1) % a = 0 :=
      periodic_along
    change bCount (markOp e (fun j => periodic event a (pref δ j))) i = tally e 0 (i+1) % a at ih
    rw [ih]
    by_cases next : e (i+1)
    · rw [ite_eq_left next] at step
      by_cases multiple : tally e 0 (i+1+1) % a = 0
      · simp [markOp,mark,next,multiple,Greedy.Op.apply]
      · simp [markOp,mark,next,multiple,Greedy.Op.apply]
        rw [step,← Nat.mod_add_mod]
        have lt := Nat.mod_lt (tally e 0 (i+1)) pos
        have ne : tally e 0 (i+1) % a + 1 ≠ a := by
          intro eq
          rw [step,← Nat.mod_add_mod,eq,Nat.mod_self] at multiple
          exact multiple rfl
        exact (Nat.mod_eq_of_lt (by omega)).symm
    · rw [ite_eq_right next,Nat.add_zero] at step
      simp [markOp,mark,next,Greedy.Op.apply,step]

private theorem unmarked_count {event mark : Nat → Prop} {u v : Nat} (le : u ≤ v)
    (unmarked : ∀ j, u < j → j ≤ v → ¬ mark j) :
    bCount (markOp event mark) v = bCount (markOp event mark) u + tally event (u+1) (v+1) := by
  classical
  induction v with
  | zero =>
    have eq : u = 0 := by omega
    subst u
    simp [bCount,tally,hitsBetween]
  | succ v ih =>
    by_cases eq : u = v+1
    · subst u
      have zero : tally event (v+1+1) (v+1+1) = 0 := tally_zero (fun _ lo hi => by omega)
      simp only [zero,Nat.add_zero]
    · have uv : u ≤ v := by omega
      have old := ih uv (fun j lo hi => unmarked j lo (by omega))
      have no := unmarked (v+1) (by omega) (Nat.le_refl _)
      have cut := tally_add event (show u+1 ≤ v+1 by omega) (show v+1 ≤ v+1+1 by omega)
      change (markOp event mark v).apply (bCount (markOp event mark) v) =
        bCount (markOp event mark) u + tally event (u+1) (v+1+1)
      rw [cut,old]
      by_cases ev : event (v+1)
      · rw [tally_one _ _ ev]
        simp [markOp,ev,no,Greedy.Op.apply,Nat.add_assoc]
      · have zero := tally_zero (P := event) (a := v+1) (b := v+1+1) (fun j lo hi => by
          rw [show j=v+1 by omega]
          exact ev)
        simp [markOp,ev,no,Greedy.Op.apply,zero]

theorem dense_of_counter {event mark : Nat → Prop} {b : Nat} (root : ¬ event 0)
    (valid : ∀ i, mark i → event i)
    (cap : ∀ n, bCount (markOp event mark) n ≤ b) :
    Dense (b+1) event mark := by
  refine ⟨valid,?_⟩
  intro u v many
  apply Classical.byContradiction
  intro none
  have uv : u < v := by have := tally_le_length event u v; omega
  have no (j) (lo : u ≤ j) (hi : j < v) : ¬ mark j := fun m => none ⟨j,lo,hi,m⟩
  by_cases zero : u = 0
  · subst u
    have head : tally event 0 1 = 0 := tally_zero (fun j _ hi => by
      rw [show j=0 by omega]; exact root)
    have total := tally_add event (Nat.zero_le 1) (show 1 ≤ v by omega)
    rw [head,Nat.zero_add] at total
    have tail := unmarked_count (event := event) (mark := mark) (u := 0) (v := v-1)
      (Nat.zero_le _) (fun j j0 jv => no j (Nat.zero_le _) (by omega))
    rw [show v-1+1 = v by omega] at tail
    simp only [Nat.zero_add] at tail
    have := cap (v-1)
    omega
  · have tail := unmarked_count (event := event) (mark := mark) (u := u-1) (v := v-1)
      (by omega) (fun j lo hi => no j (by omega) (by omega))
    rw [show u-1+1 = u by omega,show v-1+1 = v by omega] at tail
    have := cap (v-1)
    omega

theorem TreeReturns.no_root_event {hits : Fin r → Fin l → Prop} (R : TreeReturns A visible t d hits) {c : Fin d} {q : A.Q}
    {hit : Fin l → Prop} : ¬ R.event c q hit [] := by
  rintro ⟨δ,j,eq,u,ret,_⟩
  have z : j = 0 := by simpa using congrArg List.length eq
  have := ret.1
  omega

/-- The semantics of the single-clause monitor, with the regular test
of no witness and the requirement that marks occur only on events. -/
def ClauseLow {hits : Fin r → Fin l → Prop} (R : TreeReturns A visible t d hits) (hit : Fin r → Fin l → Prop) (b : Nat) :=
  ∃ mark : Marking A d r,
    (∀ i c q u, mark i c q u → R.event c q (hit i) u) ∧
    ¬ HasWitness R hit mark ∧
    ∀ i c q (δ : Word.Ray) n,
      bCount (markOp (fun j => R.event c q (hit i) (pref δ j))
        (fun j => mark i c q (pref δ j))) n ≤ b

/-- Both threshold comparisons of the last block, for the semantic
monitor of one clause and any supplied return-coloring interface. -/
theorem clause_comparison (hit : Fin r → Fin l → Prop) (R : TreeReturns A visible t d hit) (b : Nat) :
    ((¬ Counterexample A visible t hit (b+1)) → ClauseLow R hit b) ∧
    (ClauseLow R hit b → ¬ Counterexample A visible t hit (clauseBound A d r (b+1)+1)) := by
  constructor
  · intro no
    let mark : Marking A d r := fun i c q u => periodic (R.event c q (hit i)) (b+1) u
    refine ⟨mark,fun i c q u h => h.1,fun W => ?_,fun i c q δ n => ?_⟩
    · exact no (witness_to_counterexample (fun i c q δ => periodic_sparse δ) W)
    · have eq := periodic_counter (a := b+1) (Nat.succ_pos b)
        (R.no_root_event (c := c) (q := q) (hit := hit i)) δ n
      simp only [mark]
      rw [eq]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos b))
  · rintro ⟨mark,valid,noWitness,cap⟩ counter
    apply noWitness
    apply counterexample_to_witness (Nat.succ_pos b) ?_ counter
    intro i c q δ
    have root : ¬ R.event c q (hit i) (pref δ 0) := by
      simpa [pref] using R.no_root_event
    exact dense_of_counter root (fun j => valid i c q (pref δ j)) (cap i c q δ)

end Cost.Prefix
