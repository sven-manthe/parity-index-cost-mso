import Cost.DomainWidthBags

/-! A finite path with completed side trees is built from its last
vertex upwards. Keep its entry and the source of the open edge in
the root bag. If the required tree at the hole equals the entry tree,
the edge can be closed in that bag. -/
namespace Index.Domain.Width
open Factor
open Cost.Prefix.Deactivate (Generator)
open Piece.Node
variable {l w : Nat} {s t H : InputTree l}

def child (t : InputTree l) (d : Bool) : InputTree l := fun u => t (d::u)

def Closed (w : Nat) (t : InputTree l) :=
  ∃ L : Piece l w, ∃ x, x ∈ L.bag [] ∧ L.tree x = t ∧
    ∀ z b, L.Covers z (child (L.tree z) b)

def Chain (w : Nat) (t H : InputTree l) :=
  ∃ L : Piece l w, ∃ x z, x ∈ L.bag [] ∧ z ∈ L.bag [] ∧ L.tree x = t ∧
    ∀ a b, L.Covers a (child (L.tree a) b) ∨ (a = z ∧ child (L.tree a) b = H)

theorem Closed.chain (ok : Closed w t) (H : InputTree l) : Chain w t H := by
  obtain ⟨L,x,hx,eq,step⟩ := ok
  exact ⟨L,x,x,hx,hx,eq,fun a b => .inl (step a b)⟩

theorem Chain.close (ok : Chain w t t) : Closed w t := by
  obtain ⟨L,x,z,hx,hz,rfl,step⟩ := ok
  refine ⟨L,x,hx,rfl,fun a b => ?_⟩
  rcases step a b with h | ⟨rfl,eq⟩
  · exact h
  · exact ⟨x,eq.symm,[],hz,hx⟩

/-- An empty tail leaves the new head itself responsible for the
open edge. A nonempty tail supplies the two retained vertices. -/
private theorem unpack (h : s = H ∨ Chain w s H) :
    ∃ (L : Piece l w) (X : List L.V) (tip : Option L.V),
      X ⊆ L.bag [] ∧ X.length ≤ 2 ∧
      (∀ a, tip = some a → a ∈ X) ∧
      ((∃ x ∈ X, L.tree x = s) ∨ (tip = none ∧ s = H)) ∧
      ∀ a b, L.Covers a (child (L.tree a) b) ∨ (tip = some a ∧ child (L.tree a) b = H) := by
  rcases h with rfl | ⟨L,x,z,hx,hz,rfl,steps⟩
  · exact ⟨Piece.empty l w,[],none,by simp,by simp,by simp,.inr ⟨rfl,rfl⟩,fun a => nomatch a⟩
  · refine ⟨L,[x,z],some z,?_,by simp,?_,.inl ⟨x,by simp,rfl⟩,?_⟩
    · simp [hx,hz]
    · simp
    · intro a b
      exact (steps a b).imp_right fun ⟨eq,h⟩ => ⟨congrArg some eq.symm,h⟩

theorem prepend (hw : 2 ≤ w) (d : Bool) (side : Closed w (child t (!d)))
    (tail : child t d = H ∨ Chain w (child t d) H) : Chain w t H := by
  obtain ⟨L,X,tip,roots,size,keep,next,steps⟩ := unpack tail
  obtain ⟨R,y,hy,ey,other⟩ := side
  have small : 1 + X.length ≤ w+1 ∧ 1 ≤ w := by omega
  let J := Piece.join L R X y t roots hy small
  let z : Piece.Node L.V R.V := tip.elim head left
  have hhead : (head : Piece.Node L.V R.V) ∈ J.bag [] := List.Mem.head _
  have hleft (x) (hx : x ∈ X) : left x ∈ J.bag [] := List.Mem.tail _ (List.mem_map_of_mem hx)
  have hz : z ∈ J.bag [] := by
    unfold z
    cases e : tip with
    | none => exact hhead
    | some a => exact hleft a (keep a e)
  refine ⟨J,head,z,hhead,hz,rfl,?_⟩
  change ∀ (a : Piece.Node L.V R.V) (b : Bool),
    J.Covers a (child (J.tree a) b) ∨ (a = z ∧ child (J.tree a) b = H)
  intro a b
  cases a with
  | head =>
    by_cases same : b = d
    · subst b
      rcases next with ⟨x,hx,ex⟩ | ⟨zero,eq⟩
      · exact .inl ⟨left x,ex,[],hhead,hleft x hx⟩
      · exact .inr ⟨by simp [z,zero],eq⟩
    · have eq : b = !d := by cases b <;> cases d <;> simp_all
      subst b
      exact .inl ⟨right y,ey,[true],List.Mem.head _,List.Mem.tail _ (List.Mem.head _)⟩
  | left x =>
    rcases steps x b with a | ⟨eq,value⟩
    · exact .inl (Piece.left_covers L R t roots hy small a)
    · exact .inr ⟨by simp [z,eq],value⟩
  | right x =>
    exact .inl (Piece.right_covers L R t roots hy small (other x b))

theorem combine (hw : 2 ≤ w) (d : Bool) (main : Closed w (child t d))
    (side : Closed w (child t (!d))) : Closed w t :=
  (prepend hw d side (.inr (main.chain t))).close

theorem small_closed (n : Nat) (h : Generated t n) (size : n ≤ w+1) : Closed w t := by
  obtain ⟨r,f,a,eq⟩ := h
  let L : Piece l w := {
    V := Fin n
    vertices := .fin _
    tree := fun x u => a (u.foldl f x)
    bag := fun u => if u = [] then List.finRange n else []
    depth := 0
    finite := fun u hu => by simp [show u ≠ [] from fun e => by simp [e] at hu]
    size := fun u => by split <;> simp [size]
    connected := fun x => by
      refine ⟨[],by simp,?_,?_⟩
      · exact fun _ _ => List.nil_prefix
      · intro u v _ link hv
        have empty : v = [] := by split at hv <;> simp_all
        simp [List.prefix_nil.mp (empty ▸ link)]
  }
  exact ⟨L,r,List.mem_finRange _,funext eq,fun z b =>
    ⟨f z b,rfl,[],List.mem_finRange _,List.mem_finRange _⟩⟩

private theorem distinct {V : Type} (L : Listing V) : ∃ K : Listing V, K.elems.Nodup := by
  classical
  have sub (xs : List V) : ∃ ys : List V, ys.Nodup ∧ xs ⊆ ys := by
    induction xs with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons x xs ih =>
      obtain ⟨ys,ok,h⟩ := ih
      by_cases m : x ∈ ys
      · exact ⟨ys,ok,List.cons_subset.mpr ⟨m,h⟩⟩
      exact ⟨x::ys,List.nodup_cons.mpr ⟨m,ok⟩,List.cons_subset_cons _ h⟩
  obtain ⟨ys,ok,h⟩ := sub L.elems
  exact ⟨⟨ys,fun x => h (L.covers x)⟩,ok⟩

private theorem code_read {V : Type} [DecidableEq V] (L : Listing V) (nd : L.elems.Nodup)
    (i : L.Id) : L.code (L.read i) = i := by
  let j := L.code (L.read i)
  have e : L.read j = L.read i := L.read_code _
  have unique := List.pairwise_iff_getElem.mp (show List.Pairwise (· ≠ ·) L.elems from nd)
  have a : ¬ j.val < i.val := fun h => unique _ _ j.isLt i.isLt h e
  have b : ¬ i.val < j.val := fun h => unique _ _ i.isLt j.isLt h e.symm
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt b) (Nat.le_of_not_gt a))

/-- Number all vertices, choosing both successors of each vertex once
and for all. The tree carried by the target is exactly the required
child subtree, so the resulting finite generator unfolds correctly. -/
theorem Closed.width (ok : Closed w t) : WidthLE t w := by
  classical
  obtain ⟨L,root,_,rfl,steps⟩ := ok
  obtain ⟨K,nd⟩ := distinct L.vertices
  obtain ⟨top,occ⟩ := Classical.axiomOfChoice L.connected
  obtain ⟨f,step⟩ := Classical.axiomOfChoice fun a => Classical.axiomOfChoice (steps a)
  let G : Generator l K.elems.length := {
    start := K.code root
    next := fun i b => K.code (f (K.read i) b)
    label := fun i => L.tree (K.read i) []
  }
  have unfoldTree (u v : Addr) : L.tree (K.read (G.node u)) v = L.tree root (u++v) := by
    induction u using Labeling.snocInd generalizing v with
    | nil => simp [G,Generator.node]
    | snoc u d ih =>
      rw [G.at_child]
      change L.tree (K.read (K.code (f (K.read (G.node u)) d))) v = _
      rw [K.read_code,(step _ _).1,List.append_assoc]
      exact ih _
  refine ⟨_,G,funext (fun u => by simpa using! unfoldTree u []),?_⟩
  have mem (i : K.Id) (u) : i ∈ (L.bag u).map K.code ↔ K.read i ∈ L.bag u := by
    constructor
    · intro a
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp a
      rwa [K.read_code]
    · intro a
      have m := List.mem_map_of_mem (f := K.code) a
      rwa [code_read K nd] at m
  refine ⟨{
    bag := fun u => (L.bag u).map K.code
    depth := L.depth
    finite := fun u h => by simp [L.finite u h]
    size := fun u => by simpa using L.size u
    top := fun i => top (K.read i)
    member := fun i => (mem _ _).mpr (occ _).1
    above := fun i u h => (occ _).2.1 u ((mem _ _).mp h)
    between := fun i u v a b h => (mem _ _).mpr ((occ _).2.2 _ _ a b ((mem _ _).mp h))
    edge := ?_
  }⟩
  intro i b
  obtain ⟨u,hx,hy⟩ := (step (K.read i) b).2
  exact ⟨u,(mem _ _).mpr hx,List.mem_map_of_mem hy⟩

end Index.Domain.Width
