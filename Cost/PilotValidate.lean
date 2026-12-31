import Cost.PilotEnumerate
import Cost.PilotUnique

namespace Cost.Computation.Grammar
open Pilot Pilot.Tree.Joint Index Syntax
variable {X : Type 1} {e : X → Store} {n : Nat}
    {k h z : X → Nat}

def cell (full : Bool) (i j : Nat) := pair (pack (recs i j)) (pack (entries full i j))

def row (full : Bool) (limit i : Nat) :=
  vec (fun j : Fin (limit-i+1) => cell full i j.val)

theorem read_row (full : Bool) (l i j : Nat) (lt : j ≤ l-i) :
    Pilot.priority (row full l i) j = cell full i j :=
  vec_get _ (⟨j,Nat.lt_succ_of_le lt⟩ : Fin (l-i+1))

theorem enumerate (full : Bool) (depth : Builds e n h) (arity : Builds e n k) :
    Listed e n (fun x => entries full (h x) (k x)) := by
  let limit x := k x + h x
  have lim : Builds e n limit := arity.add depth
  have all : Builds e n (fun x => row full (limit x) (h x)) := by
    apply bounded (fun x i => row full (limit x) i) depth
    · apply vector (lim.sub (constant 0)).succ
      intro _ _ _ _ _ _ _
      exact constant (pair 0 0)
    intro r pass
    let d := inputAt e n r h (fun x i => row full (limit x) i)
    have inc : Access e n d (r+3) Sigma.fst := iter_access pass _
    have idx : Builds d (r+3) (fun y => y.2.1.val) := iter_index r _
    have prev : Builds d (r+3) (fun y => row full (limit y.1) y.2.1.val) := iter_acc r _
    apply vector ((inc lim).sub idx.succ).succ
    intro Y g m p incl j hj
    have le (y) : (j y).val+1 ≤ limit (p y).1 - (p y).2.1.val := by
      have lo := (p y).2.1.isLt
      have hi := (j y).isLt
      unfold limit at *
      omega
    have a := ((incl prev).atIndex hj).congr
      (fun y => read_row full _ _ _ (by have := le y; omega))
    have b := ((incl prev).atIndex hj.succ).congr (fun y => read_row full _ _ _ (le y))
    have left := a.head
    have right := a.tail
    have left' := b.head
    have right' := b.tail
    simp only [cell,head,tail,select_pair] at left right left' right'
    exact (regular_step hj left left').pair (cost_step full hj left right right')
  have found := (all.atIndex arity).congr (fun x => read_row full _ _ _ (by unfold limit; omega))
  exact found.tail.congr (by intro; simp only [cell,tail,select_pair])

def valid (k z : Nat) := ∃ p : Formula Empty k, code p = z

theorem member_iff (k z : Nat) : z ∈ entries true (len z) k ↔ valid k z := by
  unfold entries valid
  rw [List.mem_map]
  refine ⟨fun ⟨p,_,h⟩ => ⟨p,h⟩,?_⟩
  rintro ⟨p,rfl⟩
  exact ⟨p,cost_mem p true _ (by simp [code,len_ok]) (.inl rfl),rfl⟩

theorem validTest (arity : Builds e n k) (input : Builds e n z) :
    Pilot.Finite.Judges e n (fun x => valid (k x) (z x)) := by
  apply ((enumerate true input.len arity).lookup input).congr
  intro x
  rw [lookup_eq]; apply congrArg Bool.toNat; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq,member_iff]

end Cost.Computation.Grammar
