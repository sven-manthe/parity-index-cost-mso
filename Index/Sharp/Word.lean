import Index.Sharp.Cascade
import Index.Sharp.Compile
import Index.Sharp.BInfinite

/-! Effective B-parity to history-deterministic S-parity conversion.
The alphabet, counter set and state set are allowed to be empty. -/
namespace Index.Sharp
variable {X : Type} {A : Alg X}

namespace Engine
variable (D : Engine A)

def read : Trans X :=
  { D.toTrans with
    step := fun q x => D.step q (A.letter x)
    greedy := fun k q x => D.greedy k q (A.letter x) }

theorem outcome {k : Nat} {s : Nat → X} {W : Mode A k}
    (correct : D.Correct W A.elts.elems.length 1)
    (letters : ∀ i, W.Good i (i+1) (A.letter (s i)) 1)
    {u q v p} (tr : D.read.Trace s u q v p)
    (a : W.Accepts (D.read.Checks s u q v k)
      (∀ i, u i = D.read.greedy k (q i) (s i) (v i))) :
    W.Outcome p (3 * budget A k A.elts.elems.length 1) := by
  let path : Nat → D.State := fun i => ⟨i,q i,v i⟩
  apply correct.infinite path p
  · unfold path
    rw [tr.init,funext tr.zero]
    rfl
  · intro i
    exact ⟨A.letter (s i),u i,Nat.lt_succ_self _,A.rank_le _,letters i,
      a.imp (fun g => g i) (fun g => g i),tr.next i,tr.count i,tr.priority i⟩

end Engine

namespace Model
open Engine
variable {l : Nat} {T : WordTable l} (M : Model T)

def machine := (cascade M.alg M.alg.elts.elems.length).read

def threshold (k : Nat) := 3 * budget M.alg k M.alg.elts.elems.length 1

theorem greedy (k : Nat) :
    ∀ s u q v p, M.machine.Trace s u q v p →
    (∀ i, u i = M.machine.greedy k (q i) (s i) (v i)) →
    ¬ T.machine.low s (M.threshold k) → M.machine.Checks s u q v k ∧ MaxEven p := by
  let D := cascade M.alg M.alg.elts.elems.length
  intro s u q v p tr greedy high
  refine ⟨?_,?_⟩
  · intro i c
    rw [greedy]
    exact D.safe k _ _ _ c
  · let R := M.real s
    have out := D.outcome (cascade_correct (.real R : Mode M.alg k) _ _) R.letter tr greedy
    rcases (show MaxEven p ∨ ∃ b ≤ 3 * budget M.alg k M.alg.elts.elems.length 1,
        T.machine.low s b from out) with par|⟨b,le,witness⟩
    · exact par
    obtain ⟨run,init,legal,even,small⟩ := witness
    exact False.elim (high ⟨run,init,legal,even,fun c i => Nat.le_trans (small c i) le⟩)

theorem resolve (k : Nat) (s : Nat → Fin l) (high : ¬T.machine.low s (M.threshold k)) :
    M.machine.toWord.high s (fun i => M.machine.resolver k (Factor.Odd.pref s i) (s i)) k := by
  obtain ⟨u,q,v,p,tr,moves,good⟩ :=
    M.machine.decode s (fun i => M.machine.resolver k (Factor.Odd.pref s i) (s i))
  exact (good k).mpr (M.greedy k s u q v p tr (M.machine.follows tr moves) high)

theorem exclude (b : Nat) (s u q v p) (tr : M.machine.Trace s u q v p)
    (check : M.machine.Checks s u q v (M.bound b)) (par : MaxEven p)
    (low : T.machine.low s b) : False := by
  let D := cascade M.alg M.alg.elts.elems.length
  obtain ⟨C⟩ := M.cheap low
  have no := D.outcome (cascade_correct (.cheap C) _ _) C.letter tr check
  exact no par

theorem correct :
    M.machine.toWord.equivalent T.machine ∧ M.machine.toWord.historyDeterministic := by
  apply M.machine.correct T.machine
  · exact fun b => ⟨M.bound b,M.exclude b⟩
  · exact fun k => ⟨M.threshold k,M.greedy k⟩

end Model

def words : WordAlgorithm where
  convert T := (model T).machine.toWord
  correct T := (model T).correct

end Index.Sharp
