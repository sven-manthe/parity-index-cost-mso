import Cost.DomainLargeBags

/-! Ordinary tree decompositions of the underlying undirected simple graph.
The indexing tree has a finite vertex set, a root and a parent function.
A natural number strictly decreasing toward the parent witnesses that every
nonroot parent chain reaches the root. There is no bound on the arity.
Occurrence sets are connected by actual walks in the indexing tree. -/
namespace Index.Domain
open Factor

inductive BagWalk {I : Type} (parent : I → I) (S : I → Prop) : I → I → Prop
  | here {i} : S i → BagWalk parent S i i
  | step {i j k} : BagWalk parent S i j → S k →
      (parent j = k ∨ parent k = j) → BagWalk parent S i k

namespace BagWalk
variable {I : Type} {parent : I → I} {S : I → Prop} {i j k : I}

theorem last (h : BagWalk parent S i j) : S j := by
  cases h with
  | here a => exact a
  | step _ a _ => exact a

theorem trans (h : BagWalk parent S i j) (g : BagWalk parent S j k) :
    BagWalk parent S i k := by
  induction g with
  | here => exact h
  | step _ a e ih => exact .step ih a e

theorem symm (h : BagWalk parent S i j) : BagWalk parent S j i := by
  induction h with
  | here a => exact .here a
  | step p a e ih => exact (BagWalk.step (.here a) p.last e.symm).trans ih

end BagWalk

structure RootedBags {V : Type} (next : V → Bool → V) (w : Nat) where
  I : Type
  nodes : Listing I
  root : I
  parent : I → I
  rank : I → Nat
  fixed : parent root = root
  decrease : ∀ i, i ≠ root → rank (parent i) < rank i
  bag : I → List V
  set : ∀ i, (bag i).Nodup
  size : ∀ i, (bag i).length ≤ w+1
  cover : ∀ x, ∃ i, x ∈ bag i
  edge : ∀ x y, x ≠ y → (∃ d, next x d = y ∨ next y d = x) →
    ∃ i, x ∈ bag i ∧ y ∈ bag i
  connected : ∀ x i j, x ∈ bag i → x ∈ bag j →
    BagWalk parent (fun k => x ∈ bag k) i j

variable {V : Type} {next : V → Bool → V} {w : Nat}

namespace TreeBags
variable (B : TreeBags next w)

private theorem distinct (xs : List V) :
    ∃ ys : List V, ys.Nodup ∧ ys.length ≤ xs.length ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a xs ih =>
    obtain ⟨ys,nd,len,h⟩ := ih
    by_cases mem : a ∈ ys
    · refine ⟨ys,nd,Nat.le.step len,fun x => ?_⟩
      rw [List.mem_cons,← h]
      exact ⟨Or.inr,fun g => g.elim (fun e => e.symm ▸ mem) id⟩
    · exact ⟨a::ys,List.nodup_cons.mpr ⟨mem,nd⟩,Nat.succ_le_succ len,by simp [h]⟩

private abbrev Node := {u // u ∈ words B.depth}

private def parent (i : B.Node) : B.Node :=
  ⟨i.val.dropLast,(words_mem ..).mpr
    (Nat.le_trans (List.dropLast_prefix _).length_le ((words_mem ..).mp i.property))⟩

private theorem listed {x : V} {u : Addr} (h : x ∈ B.bag u) : u ∈ words B.depth := by
  apply (words_mem ..).mpr
  apply Nat.le_of_not_gt
  intro long
  rw [B.finite u long] at h
  cases h

private def highest (x : V) : B.Node := ⟨B.top x,B.listed (B.member x)⟩

private theorem to_highest (x : V) (bag : B.Node → List V)
    (same : ∀ i y, y ∈ bag i ↔ y ∈ B.bag i.val) (i : B.Node) (h : x ∈ bag i) :
    BagWalk B.parent (fun k => x ∈ bag k) (B.highest x) i := by
  have root : x ∈ bag (B.highest x) := (same ..).mpr (B.member x)
  obtain ⟨a,l⟩ := i
  induction a using Labeling.snocInd with
  | nil =>
    have e : B.highest x = ⟨[],l⟩ := Subtype.ext (List.IsPrefix.eq_of_length_le
      (B.above _ _ ((same ..).mp h)) (Nat.zero_le _))
    exact e ▸ BagWalk.here root
  | snoc a d ih =>
    have mem : x ∈ B.bag (a++[d]) := (same ..).mp h
    have above := B.above _ _ mem
    by_cases endp : B.top x = a++[d]
    · have e : B.highest x = ⟨a++[d],l⟩ := Subtype.ext endp
      exact e ▸ BagWalk.here root
    have bound : (B.top x).length ≤ a.length := by
      have strict : (B.top x).length < (a++[d]).length :=
        Nat.lt_of_not_ge fun le => endp (above.eq_of_length_le le)
      exact Nat.le_of_lt_succ (by simpa using strict)
    have pre := List.prefix_append a [d]
    have prev := B.between _ _ _ (ordered above pre bound) pre mem
    refine .step (ih (B.listed prev) ((same ..).mpr prev)) h (.inr ?_)
    exact Subtype.ext List.dropLast_concat

include B in
theorem rooted : Nonempty (RootedBags next w) := by
  obtain ⟨bag,ok⟩ := Classical.axiomOfChoice (fun i : B.Node => distinct (B.bag i.val))
  have same (i) := (ok i).2.2
  let root : B.Node := ⟨[],(words_mem ..).mpr (Nat.zero_le _)⟩
  refine ⟨⟨B.Node,⟨_,List.mem_attach _⟩,root,B.parent,fun i => i.val.length,
    Subtype.ext rfl,?_,bag,fun i => (ok i).1,fun i => Nat.le_trans (ok i).2.1 (B.size _),
    fun x => ⟨B.highest x,(same ..).mpr (B.member x)⟩,?_,?_⟩⟩
  · intro i ne
    have notNil : i.val ≠ [] := fun e => ne (Subtype.ext e)
    have pos : 0 < i.val.length := Nat.pos_of_ne_zero (fun e => notNil (List.eq_nil_of_length_eq_zero e))
    change i.val.dropLast.length < i.val.length
    rw [List.length_dropLast]
    omega
  · rintro x y _ ⟨d,rfl|rfl⟩
    · obtain ⟨u,h,k⟩ := B.edge x d
      exact ⟨⟨u,B.listed h⟩,(same ..).mpr h,(same ..).mpr k⟩
    · obtain ⟨u,h,k⟩ := B.edge y d
      exact ⟨⟨u,B.listed h⟩,(same ..).mpr k,(same ..).mpr h⟩
  · intro x i j h k
    exact (B.to_highest x bag same i h).symm.trans (B.to_highest x bag same j k)

end TreeBags
end Index.Domain
