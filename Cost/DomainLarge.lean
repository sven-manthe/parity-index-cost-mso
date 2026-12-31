import Cost.DomainLargeCycles

/-! The treewidth lower bound in Appendix B. Instead of contracting
components, take the connected forward left orbit from each address.
A deepest top bag among those orbits must meet an orbit of every index.
Decoding by fixed paths then transfers unbounded minimum treewidth. -/
namespace Index.Domain
open Factor Round
open Cost.Prefix.Deactivate (Generator)

namespace Cycles
variable {b n w : Nat} (G : Generator 2 b)

def orbit (u : Addr) (x : Fin b) := ∃ k, G.node (left u k) = x

theorem orbit_here (u : Addr) : orbit G u (G.node u) := ⟨0,by simp [left]⟩

theorem orbit_connected (u : Addr) : TreeBags.Connected G.next (orbit G u) := by
  intro T edge
  have step (k) : T (G.node (left u k)) ↔ T (G.node (left u (k+1))) := by
    rw [left_succ,G.at_child]
    exact edge _ false ⟨k,rfl⟩ ⟨k+1,by rw [left_succ,G.at_child]⟩
  have walk (k) : T (G.node u) ↔ T (G.node (left u k)) := by
    induction k with
    | zero => simp [left]
    | succ k ih => exact ih.trans (step k)
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ((walk i).symm.trans (walk j)).mp

theorem size_lower (pos : 0 < n) (eq : G.tree = tree pos)
    (B : TreeBags G.next w) : n ≤ w+1 := by
  obtain ⟨a,top⟩ := Classical.axiomOfChoice (fun u =>
    B.apex ⟨_,orbit_here G u⟩ (orbit_connected G u))
  obtain ⟨_,⟨u,rfl⟩,deep⟩ := greatest_nat
    (p := fun k => ∃ u, (a u).length = k) ⟨_,[],rfl⟩
    (b := B.depth) (by rintro _ ⟨v,rfl⟩; exact (top v).depth_le)
  have covers (j : Fin n) : ∃ v, index pos v = j ∧ G.node v ∈ B.bag (a u) := by
    obtain ⟨k,reach⟩ := reaches pos u j
    let v := left u k ++ [true]
    obtain ⟨z,here,there⟩ := B.edge (G.node (left u k)) true
    have meet := (top u).meet (top v) (deep _ ⟨v,rfl⟩)
      (u := z) ⟨_,⟨k,rfl⟩,here⟩ ⟨G.node v,orbit_here G v,by simpa only [v,G.at_child] using there⟩
    obtain ⟨_,⟨r,rfl⟩,mem⟩ := meet
    exact ⟨_,(same_index pos v r).trans reach,mem⟩
  obtain ⟨f,h⟩ := Classical.axiomOfChoice covers
  let xs := List.ofFn fun i => G.node (f i)
  have nd : xs.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    unfold xs
    rw [List.getElem_ofFn,List.getElem_ofFn]
    intro same
    have e := index_eq pos G eq same
    rw [(h _).1,(h _).1] at e
    exact (Nat.ne_of_lt lt) (congrArg Fin.val e)
  have sub : xs ⊆ B.bag (a u) := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (h i).2
  simpa [xs] using Nat.le_trans (Sharp.Alg.nodup_length nd sub) (B.size (a u))

theorem unbounded (w : Nat) :
    ∃ s : InputTree 2, (∃ n, Generated s n) ∧ ¬WidthLE s w := by
  have pos : 0 < w+2 := by omega
  refine ⟨tree pos,⟨_,generated pos⟩,?_⟩
  rintro ⟨_,G,eq,⟨B⟩⟩
  have := size_lower G pos eq B
  omega

end Cycles

variable {l : Nat}

/-- The decoder keeps the original vertex set, including any vertices
unreachable after taking shortcuts. The marker is read by relabeling,
so it does not affect the width increase. -/
theorem decode_width (access : Addr) (path : Bool → Addr) (marker : Addr)
    (read : Fin l → Fin 2) {s : InputTree 2} {t : InputTree l} {w r : Nat}
    (eq : ∀ u : Addr, read (t (u.foldl (fun a d => a ++ path d) access ++ marker)) = s u)
    (bound : ∀ b, (path b).length ≤ r) (small : WidthLE t w) :
    WidthLE s ((w+1)*(2^(r+1)-1)-1) := by
  obtain ⟨n,G,rfl,⟨B⟩⟩ := small
  let H : Generator 2 n :=
    ⟨G.node access,fun x d => (path d).foldl G.next x,
      fun x => read (G.label (marker.foldl G.next x))⟩
  refine ⟨n,H,?_,B.enlarge r path bound⟩
  have node (u : Addr) : H.node u = G.node (u.foldl (fun a d => a ++ path d) access) := by
    induction u using Labeling.snocInd with
    | nil => rfl
    | snoc u d ih =>
      rw [H.at_child,ih,List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp only [H,Generator.node,List.foldl_append]
  funext u
  rw [← eq u,Generator.tree,node]
  simp only [H,Generator.tree,Generator.node,List.foldl_append]

theorem large_width (P : Aut l) (access : Addr) (path : Bool → Addr) (marker : Addr)
    (read : Fin l → Fin 2)
    (codes : ∀ s : InputTree 2, (∃ n, Generated s n) →
      ∃ t, P.accepts t ∧ (∃ n, Generated t n) ∧ ∀ u : Addr,
        read (t (u.foldl (fun a d => a ++ path d) access ++ marker)) = s u) :
    ¬ BoundedWidth P := by
  rintro ⟨w,all⟩
  let r := max (path false).length (path true).length
  have bound (d : Bool) : (path d).length ≤ r := by
    cases d
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  obtain ⟨s,reg,no⟩ := Cycles.unbounded ((w+1)*(2^(r+1)-1)-1)
  obtain ⟨t,acc,finite,eq⟩ := codes s reg
  exact no (decode_width access path marker read eq bound (all t acc finite))

end Index.Domain
