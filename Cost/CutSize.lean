import Cost.Cutoff
import PilotObserverSize

/-! Primitive-recursive bounds on the defense recognizer and the
cutoff of its accepted finite generators. -/
namespace Cost.Prefix
open Index Index.Factor
open Pilot.Finite

private theorem option_len {Y : Type} (s : Listing Y) :
    s.option.elems.length = s.elems.length + 1 := by simp [Listing.option]

private theorem symbols_len {l : Nat} (T : TreeTable l) :
    (Limit.Monitor.symbols (Deactivate.task T).arena).elems.length =
      (T.states * 2^T.counters) * ((l*T.moves)*(2*2^T.counters)) := by
  simp only [Limit.Monitor.symbols,Limit.Task.arena,Limit.Task.vertices',Limit.Task.replies,
    Deactivate.task,Listing.prod_len,Listing.arr_len,Listing.fin_len,Listing.bool_len]

private theorem qs_len {l : Nat} (T : TreeTable l) :
    (Deactivate.qs T).elems.length = (T.states * 2^T.counters) *
      Limit.memory ((Limit.Monitor.symbols (Deactivate.task T).arena).elems.length) := by
  rw [Deactivate.qs,Listing.prod_len,Limit.memory_eq]
  simp only [Limit.Task.vertices',Deactivate.task,Listing.prod_len,Listing.arr_len,
    Listing.fin_len,Listing.bool_len]

private theorem alphabet_len {l : Nat} (T : TreeTable l) :
    (Deactivate.alphabet T).elems.length =
      l * ((2*2^T.counters)^(l*T.moves))^(Deactivate.qs T).elems.length := by
  rw [Deactivate.alphabet,Listing.prod_len,Listing.fin_len]
  congr 1
  letI := Deactivate.eqQ T
  letI := (Deactivate.task T).eqU
  unfold Deactivate.rowListing
  rw [Listing.func_len,Listing.func_len]
  change (((Listing.bool.prod (Listing.arr T.counters Listing.bool)).elems.length ^
    ((Listing.fin l).prod (Listing.fin T.moves)).elems.length) ^ _) = _
  simp only [Listing.prod_len,Listing.arr_len,Listing.fin_len,Listing.bool_len]

private theorem path_states {l : Nat} (T : TreeTable l) :
    (Deactivate.badPath T).automaton.states =
      ((Deactivate.qs T).elems.length+1)*(2*(Deactivate.qs T).elems.length+1) := by
  simp only [PathTest.automaton,Whole.automaton,Whole.rows,PathTest.whole,
    Listing.prod_len,option_len,Listing.bool_len]

private theorem path_priority {l : Nat} (T : TreeTable l) (q : (Deactivate.badPath T).automaton.Q) :
    (Deactivate.badPath T).automaton.priority q ≤
      2 * (Limit.Monitor.symbols (Deactivate.task T).arena).elems.length + 1 := by
  change (((Deactivate.badPath T).whole.rows.read q).1.map (Deactivate.priority T)).getD 0 ≤ _
  cases ((Deactivate.badPath T).whole.rows.read q).1 with
  | none => exact Nat.zero_le _
  | some p =>
    change Limit.Monitor.score (Deactivate.task T).arena p.2.2 ≤ _
    have h := List.length_filter_le p.2.2 (Limit.Monitor.symbols (Deactivate.task T).arena).elems
    unfold Limit.Monitor.score
    split <;> omega

private theorem defense_states {l : Nat} (T : TreeTable l) :
    (Deactivate.defenseAut T).states = (guidableComplement.build (Deactivate.badPath T).automaton).states := rfl

attribute [local irreducible] Deactivate.defenseAut Deactivate.qs Deactivate.alphabet
  PathTest.automaton Deactivate.task

variable {X : Type 1} {e : X → Pilot.Store} {n : Nat}
private theorem num (i : Nat) : Major e n (fun _ => i) := major (Pilot.constant i)

theorem memory_major {f : X → Nat} (h : Major e n f) :
    Major e n (fun x => Limit.memory (f x)) := by
  have two : Major e n (fun _ => 2) := num _
  have p := two.pow h
  exact (p.pow p).mul p

theorem finiteCap_major {l : X → Nat} (S : ∀ x, STree (l x))
    (hl : Major e n l)
    (hq : Major e n (fun x => (S x).tabulate.states))
    (hm : Major e n (fun x => (S x).tabulate.moves))
    (hc : Major e n (fun x => (S x).tabulate.counters)) :
    Major e n (fun x => finiteCap (S x)) := by
  let T (x : X) := (S x).tabulate
  have two : Major e n (fun _ => 2) := num _
  have one : Major e n (fun _ => 1) := num _
  have masks := two.pow hc
  have dirs := two.mul masks
  have v := hq.mul masks
  have ev : Major e n (fun x => (Limit.Monitor.symbols (Deactivate.task (T x)).arena).elems.length) := by
    simp only [symbols_len]
    exact v.mul ((hl.mul hm).mul dirs)
  have qs : Major e n (fun x => (Deactivate.qs (T x)).elems.length) := by
    simp only [qs_len]
    exact v.mul (memory_major ev)
  have lab : Major e n (fun x => (Deactivate.alphabet (T x)).elems.length) := by
    simp only [alphabet_len]
    exact hl.mul ((dirs.pow (hl.mul hm)).pow qs)
  have st : Major e n (fun x => (Deactivate.badPath (T x)).automaton.states) := by
    simp only [path_states]
    exact qs.succ.mul (two.mul qs).succ
  have compSize : Major e n (fun x => comp (Deactivate.alphabet (T x)).elems.length
      (Deactivate.badPath (T x)).automaton.states
      (2 * (Limit.Monitor.symbols (Deactivate.task (T x)).arena).elems.length + 1)) := Major.ternary comp comp_builds lab st (two.mul ev).succ
  have defSize : Major e n (fun x => (Deactivate.defenseAut (T x)).states) :=
    compSize.mono (fun x => (defense_states (T x)) ▸ comp_le _ (path_priority (T x)))
  have g : Major e n (fun x => generatorSize (S x)) :=
    Major.ternary bound bound_builds hl defSize one
  have vv := (hq.mul g).mul masks
  have ee := vv.mul ((hl.mul (hm.mul (g.mul g))).mul dirs)
  exact (memory_major ee).mul vv

end Cost.Prefix
