import PilotComparison
import PilotWordSize

/-! Uniform bounds for both searches. The dimensions of intermediate
automata are bounded without building their transition functions. -/
namespace Pilot.Finite
open Index Index.Factor Index.Factor.Optimized Index.Listing

section
variable (G : Game) (p : Fin G.states) (X : Aut G.letters)

def matrix (G : Game) := Sharp.matrixCount (W G)
private abbrev trans (G : Game) := Word.translated Sharp.words.adapt G (0 : Fin (Cost.size G))

private theorem trans_states :
    (trans G).states = ctrl (matrix G) (matrix G) := by
  let A := (Sharp.model (W G)).alg
  have eq : matrix G = A.elts.elems.length := Sharp.matrixCount_eq _
  rw [eq]
  exact cascade_states A _

private theorem trans_moves :
    (trans G).moves = moves (matrix G) (matrix G) := by
  let A := (Sharp.model (W G)).alg
  have eq : matrix G = A.elts.elems.length := Sharp.matrixCount_eq _
  rw [eq]
  exact cascade_choices A _

private theorem trans_counters :
    (trans G).counters = regs (matrix G) (matrix G) := by
  let A := (Sharp.model (W G)).alg
  have eq : matrix G = A.elts.elems.length := Sharp.matrixCount_eq _
  rw [eq]
  exact cascade_counters A _

theorem dim_v : dims G p X 7 = 2 * ctrl (matrix G) (matrix G) * X.states := by
  change ((Listing.fin (rootCost Sharp.words.adapt G p).tabulate.states).prod
    (.fin X.states)).elems.length = _
  rw [prod_len,fin_len,fin_len]
  change (Listing.bool.prod (.fin (trans G).states)).elems.length * X.states = _
  rw [prod_len,bool_len,fin_len,trans_states]

theorem dim_u : dims G p X 8 =
    G.letters * (((Word.rows G (Cost.size G)).length *
      (moves (matrix G) (matrix G) * moves (matrix G) (matrix G))) * (X.states*X.states)) := by
  change ((Listing.fin G.letters).prod ((Listing.fin (rootCost Sharp.words.adapt G p).tabulate.moves).prod
    ((Listing.fin X.states).prod (.fin X.states)))).elems.length = _
  simp only [prod_len,fin_len]
  change G.letters * (((Listing.mk (Word.rows G (Cost.size G)) Word.mem_rows).prod
    ((Listing.fin (trans G).moves).prod (Listing.fin (trans G).moves))).elems.length *
      (X.states*X.states)) = _
  simp only [prod_len,fin_len,trans_moves]

theorem dim_r : dims G p X 9 = regs (matrix G) (matrix G) := by
  change (Listing.fin (trans G).counters).elems.length = _
  rw [fin_len,trans_counters]
end

variable {X : Type 1} {e : X → Store} {n : Nat}
private theorem num (i : Nat) : Major e n (fun _ => i) := major (constant i)

theorem majorSize {s : X → Store} (a : ∀ i, Major e n (fun x => s x i)) :
    Major e n (fun x => outputSize (s x)) := by
  have two : Major e n (fun _ => 2) := num _
  have p := two.pow (a 9)
  have v := (a 7).mul p
  have u := two.pow (v.mul ((a 8).mul (two.mul p)))
  have b := ((u.pow u).mul u).mul v
  have z := two.pow (((a 4).mul ((a 5).succ.mul ((num 3).pow (a 6)))).mul (a 4))
  have small := Major.ternary (fun i j _ => Sharp.threshold i j)
    (fun h k _ => h.threshold k) z b two
  have even := Major.ternary (fun i j _ => evens i j) (fun u v _ => u.evens v) (a 2) (a 3) two
  have r := Major.ternary states (fun u v w => u.states v w) (a 0) (a 1) even
  have half := (a 1).mono (g := fun x => s x 1 / 2) (fun _ => Nat.div_le_self ..)
  have cap := Major.ternary correction (fun u v w => u.corrected v w) r half small
  have q := a 0
  have w := (a 3).succ
  exact ((((q.mul (q.mul q)).mul w).mul two).mul two).mul
    (((num 4).mul cap.succ).succ.pow ((a 1).mul w))

theorem majorDims (G : X → Game) (p : ∀ x, Fin (G x).states) (A : ∀ x, Aut (G x).letters)
    (q : Major e n (fun x => (G x).states)) (c : Major e n (fun x => (G x).colors))
    (l : Major e n (fun x => (G x).letters)) (u : Major e n (fun x => (G x).moves))
    (r : Major e n (fun x => (G x).replies)) (a : Major e n (fun x => (G x).lo))
    (w : Major e n (fun x => (G x).width)) (y : Major e n (fun x => (A x).states)) :
    ∀ i, Major e n (fun x => dims (G x) (p x) (A x) i) := by
  have two : Major e n (fun _ => 2) := num _
  have t := Major.ternary (fun i j _ => evens i j) (fun i j _ => i.evens j) a w two
  have m : Major e n (fun x => Cost.size (G x)) :=
    (Major.ternary labels (fun i j k => i.labels j k) q c t).succ
  have s : Major e n (fun x => (W (G x)).states) := by
    simp only [word_states]
    exact (two.add ((q.mul (m.mul (u.mul w.succ))).mul two)).mul (((num 4).pow w.succ).pow c)
  have b : Major e n (fun x => (W (G x)).counters) := by
    simp only [word_counters]
    exact c.mul w.succ
  have d : Major e n (fun x => Sharp.B.top (W (G x))) :=
    (((num 1).add a).add w).mono (fun x => word_top (G x))
  have j : Major e n (fun x => matrix (G x)) :=
    two.pow ((s.mul (d.succ.mul ((num 3).pow b))).mul s)
  have rows : Major e n (fun x => (Word.rows (G x) (Cost.size (G x))).length) := by
    simp only [rows_len]
    exact ((((r.mul m).succ.pow w.succ).pow u).pow m).pow q
  have mv := Major.ternary (fun i j _ => moves i j) (fun i j _ => moves_builds i j) j j two
  rintro (_|_|_|_|_|_|_|_|_|i)
  · exact q
  · exact c
  · exact a
  · exact w
  · exact s
  · exact d
  · exact b
  · change Major e n (fun x => dims (G x) (p x) (A x) 7)
    simp only [dim_v]
    exact (two.mul (Major.ternary (fun i j _ => ctrl i j) (fun i j _ => ctrl_builds i j)
      j j two)).mul y
  · change Major e n (fun x => dims (G x) (p x) (A x) 8)
    simp only [dim_u]
    exact l.mul ((rows.mul (mv.mul mv)).mul (y.mul y))
  · change Major e n (fun x => dims (G x) (p x) (A x) 9)
    simp only [dim_r]
    exact Major.ternary (fun i j _ => regs i j) (fun i j _ => regs_builds i j) j j two


variable {l lo w : X → Nat} {A B : ∀ x, Table (l x)}

private theorem colors_le {l h} (Y : Aut l) (lo w : Nat) (le : ∀ q, Y.priority q ≤ h) :
    (Y.game lo w).colors ≤ h + 1 := by
  let xs := 0 :: (List.finRange Y.states).map Y.priority
  change xs.max (by simp [xs]) + 1 ≤ _
  apply Nat.succ_le_succ
  apply (List.max_le_iff _).mpr
  intro i hi
  rcases List.mem_cons.mp hi with rfl|b
  · exact Nat.zero_le _
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp b
  exact le q

private theorem fromAut (Y : ∀ x, Aut (l x)) {h : X → Nat}
    (ta : Builds e n (fun x => table (A x)))
    (y : Major e n (fun x => (Y x).states)) (height : Major e n h)
    (le : ∀ x i, (Y x).priority i ≤ h x)
    (i : Builds e n lo) (j : Builds e n w) :
    Major e n (fun x => guidableComplement.stateCount (A x).read (Y x) (lo x) (w x)) := by
  have b := Major.ternary comp (fun u v t => comp_builds u v t)
    (major (alphabet ta)) y height
  let G (x : X) := (guidableComplement.build (Y x)).game (lo x) (w x)
  have q : Major e n (fun x => (G x).states) := b.mono (fun x => comp_le _ (le x))
  have c : Major e n (fun x => (G x).colors) :=
    b.succ.mono (fun x => colors_le _ _ _ (comp_color _ (le x)))
  have d := majorDims G (fun x => guidableComplement.start (Y x)) (fun x => (A x).read)
    q c (major (alphabet ta)) (q.mul q) (num 2) (major i) (major j) (major (countStates ta))
  apply (majorSize d).mono
  intro x
  exact Nat.le_of_eq ((outputSize_eq guidableComplement (A x).read (Y x) (lo x) (w x)).trans
    (guidableComplement.direct_size (A x).read (Y x) (lo x) (w x))).symm

theorem separator (ta : Builds e n (fun x => table (A x)))
    (tb : Builds e n (fun x => table (B x))) (i : Builds e n lo) (j : Builds e n w) :
    Major e n (fun x => (A x).separatorSize (B x) (lo x) (w x)) := by
  simp only [Table.separatorSize,Algorithms.separatorSize,Algorithms.library]
  exact fromAut (fun x => (B x).read) ta (major (countStates tb)) (major tb)
    (fun x => color_bound (B x)) i j

theorem reindex (ta : Builds e n (fun x => table (A x))) (i : Builds e n lo) (j : Builds e n w) :
    Major e n (fun x => (A x).reindexSize (lo x) (w x)) := by
  simp only [Table.reindexSize,Algorithms.reindexSize,Algorithms.separatorSize,Algorithms.library]
  have b := major (comp_builds (alphabet ta) (countStates ta) ta)
  exact fromAut (fun x => guidableComplement.build (A x).read) ta
    (b.mono (fun x => comp_le _ (color_bound (A x)))) b
    (fun x => comp_color _ (color_bound (A x))) i j
end Pilot.Finite
#print axioms Pilot.Finite.reindex
#print axioms Pilot.Finite.separator

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Finite.reindex, ``Pilot.Finite.separator] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
