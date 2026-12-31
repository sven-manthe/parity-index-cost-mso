import Cost.DomainLargeRootedBase

/-! Binary expansion without increasing bags. Replace each node by
a right-going chain of copies of its bag, with its children attached
on the left at distinct places. An occurrence subtree in the original
decomposition remains connected after this expansion. -/
namespace Index.Domain
open Factor Round

variable {V : Type} {next : V → Bool → V} {w : Nat}

namespace RootedBags
open Classical
noncomputable section
variable (B : RootedBags next w)

private def number (i : B.I) := (B.nodes.code i).val

private def address (i : B.I) : Addr :=
  if _h : i = B.root then [] else
    address (B.parent i) ++ List.replicate (B.number i) true ++ [false]
termination_by B.rank i
decreasing_by exact B.decrease i _h

private def copy (i : B.I) (k : Nat) := B.address i ++ List.replicate k true

private theorem address_eq (i : B.I) (h : i ≠ B.root) :
    B.address i = B.copy (B.parent i) (B.number i) ++ [false] := by
  rw [address,dite_eq_right h]
  rfl

private def move (z : B.I × Nat) (d : Bool) : B.I × Nat :=
  if d then (z.1,z.2+1)
  else (B.nodes.elems[z.2]?.getD B.root,0)

private def read (u : Addr) := u.foldl B.move (B.root,0)

private theorem read_right (i : B.I) (h : B.read (B.address i) = (i,0)) (k : Nat) :
    B.read (B.copy i k) = (i,k) := by
  induction k with
  | zero => simpa [copy] using h
  | succ k ih =>
    rw [show B.copy i (k+1) = B.copy i k ++ [true] by simp [copy,List.replicate_succ']]
    unfold read at *
    rw [List.foldl_append,ih]
    rfl

private theorem read_address (i : B.I) : B.read (B.address i) = (i,0) := by
  by_cases root : i = B.root
  · subst i
    rw [address,dite_eq_left rfl]
    rfl
  · have h := B.read_right _ (read_address (B.parent i)) (B.number i)
    rw [B.address_eq i root]
    unfold read at *
    rw [List.foldl_append,h,List.foldl_cons,List.foldl_nil,move]
    have lt : B.number i < B.nodes.elems.length := (B.nodes.code i).isLt
    simp only [Bool.false_eq_true,ite_false,List.getElem?_eq_getElem lt,Option.getD_some]
    exact Prod.ext (B.nodes.read_code i) rfl
termination_by B.rank i
decreasing_by exact B.decrease i root

private def copies (u : Addr) :=
  ∃ i k, k < B.nodes.elems.length ∧ u = B.copy i k

private def bags (u : Addr) : List V :=
  if B.copies u then B.bag (B.read u).1 else []

private theorem copied {k : Nat} (i : B.I) (h : k < B.nodes.elems.length) :
    B.bags (B.copy i k) = B.bag i := by
  have yes : B.copies (B.copy i k) := ⟨i,k,h,rfl⟩
  rw [bags,ite_eq_left yes,B.read_right _ (B.read_address i)]

private theorem at_address (i : B.I) : B.bags (B.address i) = B.bag i := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (B.nodes.code i).isLt
  simpa [copy] using B.copied i pos

private theorem origin {x : V} {u : Addr} (h : x ∈ B.bags u) :
    ∃ i k, k < B.nodes.elems.length ∧ u = B.copy i k ∧ x ∈ B.bag i := by
  have yes : B.copies u := by
    apply Classical.byContradiction
    intro no
    simp [bags,no] at h
  obtain ⟨i,k,lt,rfl⟩ := yes
  exact ⟨i,k,lt,rfl,by rwa [B.copied i lt] at h⟩

private theorem bounded : ∃ n, ∀ u, n < u.length → B.bags u = [] := by
  let L := B.nodes.elems.map (fun i => (B.address i).length)
  have mem (i) : (B.address i).length ∈ L := List.mem_map_of_mem (B.nodes.covers i)
  have ne : L ≠ [] := by intro nil; have h := mem B.root; rw [nil] at h; cases h
  refine ⟨L.max ne + B.nodes.elems.length,?_⟩
  intro u long
  rw [bags]
  split
  next yes =>
    obtain ⟨i,k,lt,rfl⟩ := yes
    have le : (B.address i).length ≤ L.max ne := List.le_max_of_mem (mem i)
    simp only [copy,List.length_append,List.length_replicate] at long
    omega
  · rfl

/-- All bags from a (prospective top) through the current bag u
contain x. -/
private def Span (x : V) (a u : Addr) :=
  a <+: u ∧ ∀ v, a <+: v → v <+: u → x ∈ B.bags v

private theorem descend {x : V} {a u : Addr} {d : Bool}
    (h : B.Span x a u) (last : x ∈ B.bags (u++[d])) : B.Span x a (u++[d]) := by
  have pre := List.prefix_append u [d]
  refine ⟨h.1.trans pre,?_⟩
  intro v av vu
  by_cases le : v.length ≤ u.length
  · exact h.2 _ av (TreeBags.ordered vu pre le)
  · rw [vu.eq_of_length_le (by simp; omega)]
    exact last

private theorem along {x : V} {a : Addr} {i : B.I}
    (h : B.Span x a (B.address i)) (mem : x ∈ B.bag i)
    {k : Nat} (lt : k < B.nodes.elems.length) : B.Span x a (B.copy i k) := by
  induction k with
  | zero => simpa [copy] using h
  | succ k ih =>
    have last : x ∈ B.bags (B.copy i (k+1)) := by rwa [B.copied i lt]
    rw [show B.copy i (k+1) = B.copy i k ++ [true] by simp [copy,List.replicate_succ']] at last ⊢
    exact B.descend (ih (by omega)) last

private theorem parent_span {x : V} {a : Addr}
    (least : ∀ i, x ∈ B.bag i → a.length ≤ (B.address i).length)
    {j : B.I} (here : x ∈ B.bag j) (up : x ∈ B.bag (B.parent j)) :
    B.Span x a (B.address j) ↔ B.Span x a (B.address (B.parent j)) := by
  by_cases root : j = B.root
  · rw [root,B.fixed]
  have pre : B.address (B.parent j) <+: B.address j := by
    rw [B.address_eq j root]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  constructor
  · intro h
    exact ⟨TreeBags.ordered h.1 pre (least _ up),fun v av vp => h.2 v av (vp.trans pre)⟩
  · intro h
    have last : x ∈ B.bags (B.address j) := by rwa [B.at_address]
    rw [B.address_eq j root] at last ⊢
    exact B.descend (B.along h up (B.nodes.code j).isLt) last

private theorem apex (x : V) : ∃ a : Addr, x ∈ B.bags a ∧
    ∀ u, x ∈ B.bags u → B.Span x a u := by
  obtain ⟨i,h⟩ := B.cover x
  obtain ⟨_,⟨j,mem,rfl⟩,minimal⟩ := least_nat
    (p := fun k => ∃ j, x ∈ B.bag j ∧ (B.address j).length = k) ⟨_,i,h,rfl⟩
  let a := B.address j
  have first : x ∈ B.bags a := by rw [show a = B.address j by rfl,B.at_address]; exact mem
  have least (k) (e : x ∈ B.bag k) : a.length ≤ (B.address k).length :=
    minimal _ ⟨k,e,rfl⟩
  have lift (k) (path : BagWalk B.parent (fun b => x ∈ B.bag b) j k) :
      B.Span x a (B.address k) := by
    induction path with
    | here =>
      refine ⟨List.prefix_refl _,fun v av va => ?_⟩
      rw [va.eq_of_length_le av.length_le]
      exact first
    | step old endp adjacent ih =>
      rcases adjacent with rfl|rfl
      · exact (B.parent_span least old.last endp).mp ih
      · exact (B.parent_span least endp old.last).mpr ih
  refine ⟨a,first,?_⟩
  intro u hu
  obtain ⟨k,r,lt,rfl,seen⟩ := B.origin hu
  exact B.along (lift k (B.connected x j k mem seen)) seen lt

include B in
theorem binary : Nonempty (TreeBags next w) := by
  obtain ⟨top,h⟩ := Classical.axiomOfChoice B.apex
  obtain ⟨depth,finite⟩ := B.bounded
  refine ⟨⟨B.bags,depth,finite,?_,top,fun x => (h x).1,fun x u m => ((h x).2 u m).1,
    fun x u v a b m => ((h x).2 v m).2 u a b,?_⟩⟩
  · intro u
    rw [bags]
    split
    · exact B.size _
    · simp
  · intro x d
    by_cases loop : x = next x d
    · exact ⟨top x,(h x).1,by rw [← loop]; exact (h x).1⟩
    obtain ⟨i,y,z⟩ := B.edge x _ loop ⟨d,.inl rfl⟩
    exact ⟨B.address i,by rwa [B.at_address],by rwa [B.at_address]⟩

end
end RootedBags

theorem treeBags_iff_rooted :
    Nonempty (TreeBags next w) ↔ Nonempty (RootedBags next w) :=
  ⟨fun ⟨B⟩ => B.rooted,fun ⟨B⟩ => B.binary⟩

theorem widthLE_iff_rooted {l : Nat} (t : InputTree l) (w : Nat) :
    WidthLE t w ↔ ∃ (n : Nat) (G : Cost.Prefix.Deactivate.Generator l n),
      G.tree = t ∧ Nonempty (RootedBags G.next w) := by
  simp only [WidthLE,treeBags_iff_rooted]

end Index.Domain
