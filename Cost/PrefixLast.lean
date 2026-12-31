import Cost.PrefixPublic
import Cost.PrefixDense
import Cost.PrefixSchedule

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l d r a : Nat} {A : Aut l} {V : Type} {visible : Fin l → V} {t : InputTree l}

abbrev Marking (A : Aut l) (d r : Nat) := Fin r → Fin d → A.Q → Addr → Prop

def TreeSparse {hits : Fin r → Fin l → Prop} (R : TreeReturns A visible t d hits) (hit : Fin r → Fin l → Prop)
    (mark : Marking A d r) (a : Nat) :=
  ∀ (i : Fin r) (c : Fin d) (q : A.Q) (δ : Word.Ray),
    Sparse a (fun j => R.event c q (hit i) (pref δ j)) (fun j => mark i c q (pref δ j))

def TreeDense {hits : Fin r → Fin l → Prop} (R : TreeReturns A visible t d hits) (hit : Fin r → Fin l → Prop)
    (mark : Marking A d r) (a : Nat) :=
  ∀ (i : Fin r) (c : Fin d) (q : A.Q) (δ : Word.Ray),
    Dense a (fun j => R.event c q (hit i) (pref δ j)) (fun j => mark i c q (pref δ j))

/-- The bad clause witness on marked visible input. The witnesses
are selected in a single accepted assignment of private labels. -/
def HasWitness {hits : Fin r → Fin l → Prop} (R : TreeReturns A visible t d hits) (hit : Fin r → Fin l → Prop) (mark : Marking A d r) :=
  ∃ (s : InputTree l) (ρ : A.Assignment), SameVisible visible t s ∧ A.Accepting s ρ ∧
    ∃ (I : Fin r → Interval), ForkFree I ∧ DisjointSources I ∧
      ∀ i, Passing visible t (I i).ray (fun j => R.color (pref (I i).ray j)) (hit i)
        (fun c q j => mark i c q (pref (I i).ray j)) (fun j => ρ (pref (I i).ray j))
        (I i).lo (I i).hi

def Counterexample (A : Aut l) (visible : Fin l → V) (t : InputTree l)
    (hit : Fin r → Fin l → Prop) (a : Nat) :=
  ∃ (s : InputTree l) (ρ : A.Assignment), SameVisible visible t s ∧ A.Accepting s ρ ∧
    ∀ i, AtLeast a (fun u => hit i (s u))

/-- Sparse W implies a counterexample with all r sets simultaneously
large and the same visible input. -/
theorem witness_to_counterexample {hit : Fin r → Fin l → Prop} {R : TreeReturns A visible t d hit}
    {mark : Marking A d r} (sparse : TreeSparse R hit mark a)
    (witness : HasWitness R hit mark) : Counterexample A visible t hit a := by
  obtain ⟨s,ρ,agree,accept,I,free,disj,passes⟩ := witness
  have replacements (i : Fin r) : ∃ p : Patch A visible s ρ (I i), ManyScores a (I i) (hit i) p.letters := by
    refine sparse_interval (absorbs_rebase agree (R.absorbs i (I i).ray)) (fun c q => ?_)
      ((passing_rebase agree).mp (passes i))
    exact sparse_congr (fun j => (R.event_iff (δ := (I i).ray)).trans (event_rebase agree))
      (sparse i c q (I i).ray)
  obtain ⟨patch,score⟩ := Classical.axiomOfChoice replacements
  obtain ⟨s',ρ',accept',same,many⟩ :=
    simultaneous_scores accept visible I free disj hit a patch score
  exact ⟨s',ρ',fun u => (agree u).trans (same u).symm,accept',many⟩

def clauseStretch (A : Aut l) (d r a : Nat) := r*((2+2*a*A.states)^d+1)
def clauseBound (A : Aut l) (d r a : Nat) := 2^(r*clauseStretch A d r a)-1

theorem clauseBound_succ (A : Aut l) (d r a : Nat) :
    clauseBound A d r a + 1 = 2^(r*clauseStretch A d r a) := by
  have pos : 0 < 2 ^ (r*clauseStretch A d r a) := Nat.pow_pos (by decide)
  unfold clauseBound
  omega

/-- A sufficiently large counterexample on densely marked input
supplies fork-free disjoint intervals in its original accepting run. -/
theorem counterexample_to_witness {hit : Fin r → Fin l → Prop} {R : TreeReturns A visible t d hit}
    {mark : Marking A d r} (pos : 0 < a) (dense : TreeDense R hit mark a)
    (counter : Counterexample A visible t hit (clauseBound A d r a+1)) :
    HasWitness R hit mark := by
  obtain ⟨s,ρ,agree,accept,large⟩ := counter
  refine ⟨s,ρ,agree,accept,?_⟩
  by_cases zero : r = 0
  · subst r
    exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  · have rp : 0 < r := by omega
    let L := (2+2*a*A.states)^d
    let H := clauseStretch A d r a
    have Hpos : 0 < H := Nat.mul_pos rp (Nat.succ_pos L)
    have rays (i : Fin r) : ∃ δ : Word.Ray, ∃ n, r*H < tally (Scores (hit i) s δ) 0 n := by
      have many := large i
      rw [clauseBound_succ] at many
      exact many_nodes_score many
    obtain ⟨ray,reach⟩ := Classical.axiomOfChoice rays
    let score i := Scores (hit i) s (ray i)
    obtain ⟨start,finish,allocated,apart⟩ := schedule score Hpos (List.finRange r)
      (List.nodup_finRange _) (start := 0) (fun i _ => by
        obtain ⟨n,above⟩ := reach i
        exact ⟨n,Nat.zero_le _,by simpa only [List.length_finRange] using Nat.le_of_lt above⟩)
    have find (i : Fin r) : ∃ I : Interval, I.ray = ray i ∧ start i ≤ I.lo ∧ I.hi ≤ finish i ∧
        (∀ j, I.lo ≤ j → j < I.hi → ¬ IsFork ray i j) ∧
        Passing visible t I.ray (fun j => R.color (pref I.ray j)) (hit i)
          (fun c q j => mark i c q (pref I.ray j)) (fun j => ρ (pref I.ray j)) I.lo I.hi := by
      have alloc := allocated i (List.mem_finRange i)
      obtain ⟨b,e,bs,ee,sub,free⟩ := avoid_forks i (Nat.le_of_lt alloc.2.1)
        (L := L) (show r*(L+1) ≤ tally (score i) (start i) (finish i) from Nat.le_of_eq alloc.2.2.symm)
      have found : ∃ u v, b ≤ u ∧ v ≤ e ∧
          Passing visible s (ray i) (fun j => R.color (pref (ray i) j)) (hit i)
            (fun c q j => mark i c q (pref (ray i) j)) (fun j => ρ (pref (ray i) j)) u v := by
        apply Classical.byContradiction
        intro no
        have bound := dense_interval accept pos (fun k pos => R.present (pref (ray i) k)
          (fun eq => by have := congrArg List.length eq; simp at this; omega))
          (absorbs_rebase agree (R.absorbs i (ray i)))
          (fun c q => dense_congr
            (fun j => (R.event_iff (δ := ray i)).trans (event_rebase agree))
            (dense i c q (ray i)))
          (u := b) (v := e) (fun u v bu ve h => no ⟨u,v,bu,ve,h⟩)
        exact Nat.not_lt_of_ge bound sub
      obtain ⟨u,v,lo,hi,passes⟩ := found
      have uv : u < v := by
        obtain ⟨_,_,_,_,a,b,ua,ab,bv,_,_⟩ := passes
        omega
      exact ⟨⟨ray i,u,v,uv⟩,rfl,Nat.le_trans bs lo,Nat.le_trans hi ee,
        fun j uj jv => free j (Nat.le_trans lo uj) (Nat.lt_of_lt_of_le jv hi),
        (passing_rebase agree).mpr passes⟩
    obtain ⟨I,found⟩ := Classical.axiomOfChoice find
    refine ⟨I,?_,?_,fun i => (found i).2.2.2.2⟩
    · intro i j k lo hi same
      apply Classical.byContradiction
      intro diff
      have forbid := (found i).2.2.2.1 k lo hi
      apply forbid
      refine ⟨j,?_,?_⟩
      · simpa only [(found i).1,(found j).1] using same
      · simpa only [(found i).1,(found j).1] using diff
    · intro i j k il ih jl jh _
      apply Classical.byContradiction
      intro ne
      have a := (found i).2.1
      have b := (found i).2.2.1
      have c := (found j).2.1
      have d' := (found j).2.2.1
      rcases apart i j (List.mem_finRange i) (List.mem_finRange j) ne with h | h <;> omega

end Cost.Prefix
