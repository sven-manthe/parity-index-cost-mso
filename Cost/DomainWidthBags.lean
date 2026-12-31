import Cost.DomainWidth

/-! Composition of finite tree decompositions. While assembling
generators, label each vertex by the entire tree it must produce.
An edge may be chosen whenever its endpoint has the required label
and appears in a common bag with the source. -/
namespace Index.Domain.Width
open Factor
open Cost.Prefix.Deactivate (Generator)
variable {l w : Nat} {V : Type}

/-- Highest occurrence and connectedness of the entire occurrence set. -/
def Connected (p : Addr → Prop) :=
  ∃ a, p a ∧ (∀ u, p u → a <+: u) ∧ ∀ u v, a <+: u → u <+: v → p v → p u

structure Piece (l w : Nat) where
  V : Type
  vertices : Listing V
  tree : V → InputTree l
  bag : Addr → List V
  depth : Nat
  finite : ∀ u, depth < u.length → bag u = []
  size : ∀ u, (bag u).length ≤ w+1
  connected : ∀ x, Connected (fun u => x ∈ bag u)

private theorem lift_connected {p q : Addr → Prop} (d : Bool) (old : Connected p)
    (layer : ∀ b u, q (b::u) ↔ b = d ∧ p u) (root : q [] → p []) : Connected q := by
  obtain ⟨a,member,above,between⟩ := old
  by_cases h : q []
  · have eq := List.prefix_nil.mp (above [] (root h))
    subst a
    refine ⟨[],h,fun _ _ => List.nil_prefix,?_⟩
    rintro (_|⟨b,u⟩) (_|⟨c,v⟩) _ link ok
    · exact h
    · exact h
    · simp at link
    obtain ⟨rfl,sub⟩ := List.cons_prefix_cons.mp link
    obtain ⟨eq,hv⟩ := (layer _ _).mp ok
    exact (layer _ _).mpr ⟨eq,between u v (List.nil_prefix) sub hv⟩
  refine ⟨d::a,(layer _ _).mpr ⟨rfl,member⟩,?_,?_⟩
  · rintro (_|⟨b,u⟩) hu
    · contradiction
    obtain ⟨eq,hu⟩ := (layer _ _).mp hu
    exact List.cons_prefix_cons.mpr ⟨eq.symm,above _ hu⟩
  · rintro (_|⟨b,u⟩) (_|⟨c,v⟩) first link ok
    · contradiction
    · simp at first
    · contradiction
    obtain ⟨rfl,sub⟩ := List.cons_prefix_cons.mp link
    obtain ⟨eq,hu⟩ := List.cons_prefix_cons.mp first
    exact (layer _ _).mpr ⟨eq.symm,between u v hu sub ((layer _ _).mp ok).2⟩

namespace Piece

inductive Node (V W : Type)
  | head
  | left (x : V)
  | right (y : W)
open Node

variable (L R : Piece l w) (X : List L.V) (y : R.V)

/-- A private two-element bag for the bridge to the side tree.
The main bag can then keep both ends of a path at width two. -/
def sideBags : Addr → List (Node L.V R.V)
  | [] => [head,right y]
  | false::_ => []
  | true::u => (R.bag u).map right

def bags : Addr → List (Node L.V R.V)
  | [] => head :: X.map left
  | false::u => (L.bag u).map left
  | true::u => sideBags L R y u

private def enumeration : Listing (Node L.V R.V) :=
  ⟨head :: L.vertices.elems.map left ++ R.vertices.elems.map right,by
    rintro (_|x|x) <;> simp [L.vertices.covers,R.vertices.covers]⟩

private theorem joined_connected (roots : X ⊆ L.bag []) (hy : y ∈ R.bag [])
    (x : Node L.V R.V) : Connected (fun a => x ∈ bags L R X y a) := by
  cases x with
  | head =>
    apply lift_connected true (p := fun v => v = [])
    · exact ⟨[],rfl,fun _ _ => List.nil_prefix,fun _ _ _ a b => List.prefix_nil.mp (b ▸ a)⟩
    · rintro (_|_) (_|⟨_|_,u⟩) <;> simp [bags,sideBags]
    · simp
  | left x =>
    apply lift_connected false (L.connected x)
    · rintro (_|_) (_|⟨_|_,u⟩) <;> simp [bags,sideBags]
    · simpa [bags] using (show x ∈ X → x ∈ L.bag [] from fun h => roots h)
  | right x =>
    have sub : Connected (fun a => right x ∈ sideBags L R y a) := by
      apply lift_connected true (R.connected x)
      · intro b u
        cases b <;> simp [sideBags]
      · simp [sideBags]
        rintro rfl
        exact hy
    apply lift_connected true sub
    · intro b u
      cases b <;> simp [bags]
    · simp [bags]

def join (t : InputTree l) (roots : X ⊆ L.bag []) (hy : y ∈ R.bag [])
    (small : 1 + X.length ≤ w+1 ∧ 1 ≤ w) : Piece l w where
  V := Node L.V R.V
  vertices := enumeration L R
  tree
    | head => t
    | left x => L.tree x
    | right z => R.tree z
  bag := bags L R X y
  depth := max L.depth R.depth + 2
  finite := by
    rintro (_|⟨_|_,u⟩) h
    · simp at h
    · simp only [List.length_cons] at h
      simp [bags,L.finite u (by omega)]
    · rcases u with _|⟨_|_,u⟩
      · simp at h
      · rfl
      · simp only [List.length_cons] at h
        simp [bags,sideBags,R.finite u (by omega)]
  size := by
    rintro (_|⟨_|_,u⟩)
    · simp only [bags,List.length_cons,List.length_map]
      omega
    · simpa [bags] using L.size u
    · rcases u with _|⟨_|_,u⟩
      · simp [bags,sideBags]; omega
      · exact Nat.zero_le _
      · simpa [bags,sideBags] using R.size u
  connected := joined_connected L R X y roots hy

def Covers (x : L.V) (s : InputTree l) :=
  ∃ z, L.tree z = s ∧ ∃ a, x ∈ L.bag a ∧ z ∈ L.bag a

variable {X y}
theorem left_covers (t : InputTree l) (roots : X ⊆ L.bag []) (hy : y ∈ R.bag [])
    (small : 1 + X.length ≤ w+1 ∧ 1 ≤ w) {x s} (h : L.Covers x s) :
    (join L R X y t roots hy small).Covers (left x) s := by
  obtain ⟨z,rfl,a,u,v⟩ := h
  exact ⟨left z,rfl,false::a,List.mem_map_of_mem u,List.mem_map_of_mem v⟩

theorem right_covers (t : InputTree l) (roots : X ⊆ L.bag []) (hy : y ∈ R.bag [])
    (small : 1 + X.length ≤ w+1 ∧ 1 ≤ w) {x s} (h : R.Covers x s) :
    (join L R X y t roots hy small).Covers (right x) s := by
  obtain ⟨z,rfl,a,u,v⟩ := h
  exact ⟨right z,rfl,true::true::a,List.mem_map_of_mem u,List.mem_map_of_mem v⟩

def empty (l w : Nat) : Piece l w where
  V := Empty
  vertices := ⟨[],fun x => nomatch x⟩
  tree x := nomatch x
  bag _ := []
  depth := 0
  finite _ _ := rfl
  size _ := Nat.zero_le _
  connected x := nomatch x

end Piece
end Index.Domain.Width
