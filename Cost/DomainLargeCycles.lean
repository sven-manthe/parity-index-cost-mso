import Cost.DomainLargeBags

/-! Regular bit trees with large minimum generator treewidth.
The i-th left cycle has n+i positions. A one at position zero
makes the period visible from every starting position. A right
edge from position k enters cycle k mod n at position zero. -/
namespace Index.Domain.Cycles
open Factor
open Cost.Prefix.Deactivate (Generator)

abbrev Vertex (n : Nat) := Σ i : Fin n, Fin (n+i.val)

variable {n : Nat} (pos : 0 < n)

def vertices (n : Nat) : Listing (Vertex n) where
  elems := (List.finRange n).flatMap fun i =>
    (List.finRange (n+i.val)).map fun j => ⟨i,j⟩
  covers v := List.mem_flatMap.mpr ⟨v.1,List.mem_finRange _,
    List.mem_map.mpr ⟨v.2,List.mem_finRange _,rfl⟩⟩

def next (v : Vertex n) : Bool → Vertex n
  | false => ⟨v.1,⟨(v.2.val+1) % (n+v.1.val),Nat.mod_lt _ (by omega)⟩⟩
  | true => ⟨⟨v.2.val % n,Nat.mod_lt _ pos⟩,⟨0,by omega⟩⟩

def start : Vertex n := ⟨⟨0,pos⟩,⟨0,by omega⟩⟩
def atNode (u : Addr) := u.foldl (next pos) (start pos)
def label (v : Vertex n) : Fin 2 := if v.2.val = 0 then 1 else 0
def tree : InputTree 2 := fun u => label (atNode pos u)

theorem generated : Generated (tree pos) (vertices n).elems.length := by
  classical
  let L := vertices n
  let root := L.code (start pos)
  let step (i : L.Id) d := L.code (next pos (L.read i) d)
  have run (u : Addr) : L.read (u.foldl step root) = atNode pos u := by
    induction u using Labeling.snocInd with
    | nil => exact L.read_code _
    | snoc u d ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp only [step,Listing.read_code,ih,atNode,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact ⟨root,step,fun i => label (L.read i),fun u => congrArg label (run u)⟩

def left (u : Addr) (k : Nat) := u ++ List.replicate k false

theorem left_succ (u : Addr) (k : Nat) : left u (k+1) = left u k ++ [false] := by
  simp [left,List.replicate_succ']

def index (u : Addr) := (atNode pos u).1
def period (u : Addr) := n + (index pos u).val
def offset (u : Addr) := (atNode pos u).2.val

theorem offset_lt (u : Addr) : offset pos u < period pos u :=
  (atNode pos u).2.isLt

theorem child (u : Addr) (d : Bool) :
    atNode pos (u++[d]) = next pos (atNode pos u) d := by
  simp [atNode,List.foldl_append]

theorem same_index (u : Addr) (k : Nat) : index pos (left u k) = index pos u := by
  induction k with
  | zero => simp [left]
  | succ k ih =>
    rw [left_succ]
    exact (show index pos (left u k ++ [false]) = index pos (left u k) by
      rw [index,child]; rfl).trans ih

theorem turn (u : Addr) (k : Nat) :
    offset pos (left u k) = (offset pos u + k) % period pos u := by
  induction k with
  | zero => simp [left,Nat.mod_eq_of_lt (offset_lt pos u)]
  | succ k ih =>
    rw [left_succ,offset,child]
    change (offset pos (left u k) + 1) % period pos (left u k) = _
    rw [show period pos (left u k) = period pos u by rw [period,same_index]; rfl,
      ih,Nat.mod_add_mod,Nat.add_assoc]

/-- Every cycle has access to every index via a left path and one
right edge. The starting offset is arbitrary. -/
theorem reaches (u : Addr) (j : Fin n) :
    ∃ k, index pos (left u k ++ [true]) = j := by
  let k := period pos u - offset pos u + j.val
  have full : offset pos u + k = period pos u + j.val := by
    unfold k
    rw [← Nat.add_assoc,
      Nat.add_sub_of_le (Nat.le_of_lt (offset_lt pos u))]
  have lt : j.val < period pos u := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right ..)
  refine ⟨k,Fin.ext ?_⟩
  rw [index,child]
  change offset pos (left u k) % n = _
  rw [turn,full,Nat.add_mod_left,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt j.isLt]

theorem one (u : Addr) (k : Nat) :
    tree pos (left u k) = 1 ↔ (offset pos u + k) % period pos u = 0 := by
  rw [← turn]
  simp [tree,label,offset]

private theorem shorter {u v : Addr}
    (same : ∀ k, tree pos (left u k) = tree pos (left v k)) :
    period pos v ≤ period pos u := by
  let r := period pos u - offset pos u
  have startEq : offset pos u + r = period pos u :=
    Nat.add_sub_of_le (Nat.le_of_lt (offset_lt pos u))
  have hit (k : Nat) (h : (offset pos u + k) % period pos u = 0) :
      (offset pos v + k) % period pos v = 0 :=
    (one pos v k).mp ((same k).symm.trans ((one pos u k).mpr h))
  have first := hit r (by rw [startEq,Nat.mod_self])
  have second := hit (r + period pos u)
    (by rw [← Nat.add_assoc,startEq,Nat.add_mod_right,Nat.mod_self])
  rw [← Nat.add_assoc,← Nat.mod_add_mod (offset pos v + r),first,Nat.zero_add] at second
  exact Nat.le_of_dvd (Nat.lt_of_le_of_lt (Nat.zero_le _) (offset_lt pos u))
    (Nat.dvd_of_mod_eq_zero second)

/-- No generator can identify reachable vertices of different
indices. Two consecutive ones give divisibility in each direction. -/
theorem index_eq {b : Nat} (G : Generator 2 b) (eq : G.tree = tree pos)
    {u v : Addr} (same : G.node u = G.node v) : index pos u = index pos v := by
  have labels (k) : tree pos (left u k) = tree pos (left v k) := by
    have e : G.node (left u k) = G.node (left v k) := by
      unfold Generator.node at same ⊢
      rw [left,left,List.foldl_append,List.foldl_append,same]
    rw [← eq]
    exact congrArg G.label e
  have le := shorter pos labels
  have ge := shorter pos (u := v) (v := u) (fun k => (labels k).symm)
  exact Fin.ext (Nat.add_left_cancel (Nat.le_antisymm ge le))

end Index.Domain.Cycles
