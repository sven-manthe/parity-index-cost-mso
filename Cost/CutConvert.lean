import Cost.CutSize

/-! Primitive-recursive bounds on B-to-S conversion, independent of transitions. -/
namespace Cost.Prefix.Convert
open Index Index.Factor
open Pilot.Finite

private theorem slots_le (w t : Nat) : Routing.slots w t ≤ 3^(w+t) := by
  induction t generalizing w with
  | zero =>
    cases w
    · simp [Routing.slots]
    · rw [Routing.slots]
      exact Nat.pow_pos (by decide)
  | succ t ih =>
    induction w with
    | zero => simp [Routing.slots]
    | succ w iw =>
      rw [Routing.slots]
      have h := ih (w+1)
      have eq : w+1+t = w+(t+1) := by omega
      rw [eq] at h
      rw [show w+1+(t+1) = w+(t+1)+1 by omega,Nat.pow_succ]
      omega

private theorem factorial_le (d : Nat) : Counter.factorial d ≤ (d+1)^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Counter.factorial,Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ _) _)) (Nat.le_succ _)

private theorem series_le (a d : Nat) : Counter.series a d ≤ (a+1)^d := by
  induction d with
  | zero => simp [Counter.series]
  | succ d ih =>
    rw [Counter.series,Nat.pow_succ a,Nat.pow_succ (a+1),Nat.mul_add,Nat.mul_one,Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)) ih

section Exact
variable {l : Nat} (G : Multi.Game l)

private theorem memories_len : G.memories.elems.length =
    Counter.factorial G.digits * (G.slots + 1) := by
  simp only [Multi.Game.memories,Listing.prod_len,Counter.orders_length,
    List.length_finRange,Listing.fin_len]

private theorem rows_len : G.rows.elems.length =
    ((((G.replies+1)*G.memories.elems.length)^G.actions)^G.memories.elems.length)^G.states := by
  unfold Multi.Game.rows
  rw [Listing.arr_len]
  letI : DecidableEq G.Mem := inferInstance
  rw [Listing.func_len]
  simp only [Listing.arr_len,Listing.prod_len,Listing.fin_len]

private theorem tab_states (a : G.Marks) : (Multi.Game.tab a).states =
    2 + 2*(G.states*(G.memories.elems.length*G.actions)) := by
  simp only [Multi.Game.tab,BWord.tabulate,Multi.Game.tester,Multi.Game.wordStates,
    List.length_cons,List.length_map,Listing.prod_len,Listing.fin_len,Listing.bool_len]
  omega

private theorem tab_top (a : G.Marks) : Sharp.B.top (Multi.Game.tab a) ≤ 2*(G.pairs+1) := by
  apply top_le
  intro i x j
  change Multi.Game.paint ((Multi.Game.tester a).states.read i) (G.symbols.read x) ≤ _
  cases ((Multi.Game.tester a).states.read i) with
  | seek => simp only [Multi.Game.paint]; omega
  | done => exact Nat.zero_le _
  | active b q m u => exact Nat.le_of_lt (G.color _ _ _ _).isLt

private theorem tab_regs (a : G.Marks) : (Multi.Game.tab a).counters = G.digits :=
  Listing.fin_len _

private theorem word_states (a : G.Marks) :
    (Multi.Game.word a).states = ctrl (Sharp.matrixCount (Multi.Game.tab a))
      (Sharp.matrixCount (Multi.Game.tab a)) := by
  let A := (Sharp.model (Multi.Game.tab a)).alg
  have eq : Sharp.matrixCount (Multi.Game.tab a) = A.elts.elems.length := Sharp.matrixCount_eq _
  simp only [Multi.Game.word,Sharp.Model.machine,Sharp.Engine.read,Sharp.Trans.toWord]
  change (Sharp.Engine.cascade A A.elts.elems.length).states.elems.length = _
  exact (cascade_states A A.elts.elems.length).trans (congrArg (fun m => ctrl m m) eq.symm)

private theorem word_moves (a : G.Marks) :
    (Multi.Game.word a).moves = moves (Sharp.matrixCount (Multi.Game.tab a))
      (Sharp.matrixCount (Multi.Game.tab a)) := by
  let A := (Sharp.model (Multi.Game.tab a)).alg
  have eq : Sharp.matrixCount (Multi.Game.tab a) = A.elts.elems.length := Sharp.matrixCount_eq _
  simp only [Multi.Game.word,Sharp.Model.machine,Sharp.Engine.read,Sharp.Trans.toWord]
  change (Sharp.Engine.cascade A A.elts.elems.length).choices.elems.length = _
  exact (cascade_choices A A.elts.elems.length).trans (congrArg (fun m => moves m m) eq.symm)

private theorem word_regs (a : G.Marks) :
    (Multi.Game.word a).counters = regs (Sharp.matrixCount (Multi.Game.tab a))
      (Sharp.matrixCount (Multi.Game.tab a)) := by
  let A := (Sharp.model (Multi.Game.tab a)).alg
  have eq : Sharp.matrixCount (Multi.Game.tab a) = A.elts.elems.length := Sharp.matrixCount_eq _
  simp only [Multi.Game.word,Sharp.Model.machine,Sharp.Engine.read,Sharp.Trans.toWord]
  change (Sharp.Engine.cascade A A.elts.elems.length).counters.elems.length = _
  exact (cascade_counters A A.elts.elems.length).trans (congrArg (fun m => regs m m) eq.symm)

end Exact

attribute [local irreducible] Multi.Game.memories Multi.Game.rows Multi.Game.tab
  Multi.Game.word Sharp.model

variable {X : Type 1} {e : X → Pilot.Store} {n : Nat}
private theorem num (i : Nat) : Major e n (fun _ => i) := major (Pilot.constant i)

theorem factorial_major {d : X → Nat} (hd : Major e n d) :
    Major e n (fun x => Counter.factorial (d x)) :=
  (hd.succ.pow hd).mono (fun x => factorial_le (d x))

private theorem total_major {l : X → Nat} (G : ∀ x, Multi.Game (l x))
    (q : Major e n (fun x => (G x).states)) (d : Major e n (fun x => (G x).digits)) :
    Major e n (fun x => (G x).total) :=
  q.mul (factorial_major d)

private theorem memories_major {l : X → Nat} (G : ∀ x, Multi.Game (l x))
    (q : Major e n (fun x => (G x).states)) (d : Major e n (fun x => (G x).digits))
    (p : Major e n (fun x => (G x).pairs)) :
    Major e n (fun x => (G x).memories.elems.length) := by
  have sl : Major e n (fun x => (G x).slots) :=
    ((num 3).pow ((total_major G q d).add p.succ)).mono (fun x => slots_le ..)
  simp only [memories_len]
  exact (factorial_major d).mul sl.succ

private theorem matrix_major {l : X → Nat} (G : ∀ x, Multi.Game (l x))
    (a : ∀ x, (G x).Marks)
    (q : Major e n (fun x => (G x).states)) (u : Major e n (fun x => (G x).actions))
    (d : Major e n (fun x => (G x).digits)) (p : Major e n (fun x => (G x).pairs)) :
    Major e n (fun x => Sharp.matrixCount (Multi.Game.tab (a x))) := by
  have two : Major e n (fun _ => 2) := num _
  have mem := memories_major G q d p
  have st : Major e n (fun x => (Multi.Game.tab (a x)).states) := by
    simp only [tab_states]
    exact two.add (two.mul (q.mul (mem.mul u)))
  have top : Major e n (fun x => Sharp.B.top (Multi.Game.tab (a x))) :=
    (two.mul p.succ).mono (fun x => tab_top (G x) (a x))
  simp only [Sharp.matrixCount,tab_regs]
  exact two.pow ((st.mul (top.succ.mul ((num 3).pow d))).mul st)

variable {l : X → Nat} (B : ∀ x, Cost.BTree (l x))
  (q : Major e n (fun x => (B x).states)) (u : Major e n (fun x => (B x).actions))
  (d : Major e n (fun x => (B x).digits)) (p : Major e n (fun x => (B x).pairs))

include q u d p

theorem converted_states :
    Major e n (fun x => (B x).convert.tabulate.states) := by
  have two : Major e n (fun _ => 2) := num _
  have j := matrix_major (fun x => (B x).tagged) (fun x => (B x).starts) q u d p
  have c := Major.ternary (fun i j _ => ctrl i j) (fun h k _ => ctrl_builds h k) j j two
  change Major e n (fun x => (Listing.bool.prod
    (Listing.fin (Multi.Game.word (B x).starts).states)).elems.length)
  simp only [Listing.prod_len,Listing.bool_len,Listing.fin_len,word_states]
  exact two.mul c

theorem converted_moves :
    Major e n (fun x => (B x).convert.tabulate.moves) := by
  have two : Major e n (fun _ => 2) := num _
  have j := matrix_major (fun x => (B x).tagged) (fun x => (B x).starts) q u d p
  have m := Major.ternary (fun i j _ => moves i j) (fun h k _ => moves_builds h k) j j two
  have mem := memories_major (fun x => (B x).tagged) q d p
  have rows : Major e n (fun x => (B x).tagged.rows.elems.length) := by
    simp only [rows_len]
    exact ((((two.mul mem).pow u).pow mem).pow q)
  change Major e n (fun x => ((B x).tagged.rows.prod
    ((Listing.fin (Multi.Game.word (B x).starts).moves).prod
      (Listing.fin (Multi.Game.word (B x).starts).moves))).elems.length)
  simp only [Listing.prod_len,Listing.fin_len,word_moves]
  exact rows.mul (m.mul m)

theorem converted_counters :
    Major e n (fun x => (B x).convert.tabulate.counters) := by
  have two : Major e n (fun _ => 2) := num _
  have j := matrix_major (fun x => (B x).tagged) (fun x => (B x).starts) q u d p
  change Major e n (fun x => (Listing.fin (Multi.Game.word (B x).starts).counters).elems.length)
  simp only [Listing.fin_len,word_regs]
  exact Major.ternary (fun i j _ => regs i j) (fun h k _ => regs_builds h k) j j two

theorem down_major {k : X → Nat} (hk : Major e n k) :
    Major e n (fun x => (B x).down (k x)) := by
  let G (x : X) := (B x).tagged
  have two : Major e n (fun _ => 2) := num _
  have j := matrix_major G (fun x => (B x).starts) q u d p
  have h : Major e n (fun x => (Sharp.model (Multi.Game.tab (B x).starts)).threshold (k x)) := by
    simp only [Sharp.threshold_eq,← Sharp.matrixCount_eq]
    exact Major.ternary (fun a b _ => Sharp.threshold a b) (fun a b _ => a.threshold b) j hk two
  have margin : Major e n (fun x => (G x).margin
      ((Sharp.model (Multi.Game.tab (B x).starts)).threshold (k x))) := by
    exact ((((total_major G q d).add p.succ).mul two).mul h).mono
      (fun x => Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le ..)))
  have base := ((two.mul margin).add h).add two
  exact (base.succ.pow d).mono (fun x => series_le ..)

end Cost.Prefix.Convert
