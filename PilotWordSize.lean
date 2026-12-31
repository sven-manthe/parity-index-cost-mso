import PilotObserverSize
import Index.WordConversion

/-! Exact dimensions for the tester on decorated words. -/
namespace Pilot.Finite
open Index Index.Factor Index.Listing

abbrev W (G : Game) :=
  (Word.tester G (0 : Fin (Cost.size G))).tabulate (Word.letters G (Cost.size G))

private theorem functions_len {X : Type} (xs : List X) (m : Nat) :
    (Enumeration.functions xs m).length = xs.length ^ m := by
  induction m with
  | zero => simp [Enumeration.functions]
  | succ m ih =>
    simp [Enumeration.functions,List.length_flatMap,List.map_const',
      List.sum_replicate_nat,ih,Nat.pow_succ]

theorem rows_len (G : Game) (m : Nat) :
    (Word.rows G m).length = ((((G.replies*m+1)^(G.width+1))^G.moves)^m)^G.states := by
  simp [Word.rows,Word.outputs,functions_len,List.length_flatMap,List.map_const',
    List.sum_replicate_nat]

private theorem machine_len (G : Game) {m : Nat} (i : Fin m) :
    (Word.machine G i).states.elems.length =
      2 + (G.states * (m * (G.moves * (G.width+1)))) * 2 := by
  let frames : List (Word.Frame G m) :=
    (List.finRange G.states).flatMap fun q =>
    (List.finRange m).flatMap fun k =>
    (List.finRange G.moves).flatMap fun u =>
    (List.finRange (G.width+1)).map fun l => ⟨q,k,(u,l)⟩
  let states : List (Word.MachineState G m) :=
    [.seek,.done] ++ frames.flatMap (fun x => [.first x,.current x])
  change states.length = _
  simp [states,frames,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  omega

theorem word_states (G : Game) : (W G).states =
    (2 + (G.states * ((Cost.size G) * (G.moves * (G.width+1)))) * 2) *
      (4^(G.width+1))^G.colors := by
  simp only [W,BWord.tabulate,Word.tester,Emitter.compile,prod_len,arr_len,bool_len,machine_len]

theorem word_counters (G : Game) : (W G).counters = G.colors * (G.width+1) := by
  simp only [W,BWord.tabulate,Word.tester,Emitter.compile,prod_len,fin_len]

private theorem machine_color (G : Game) {m : Nat} (i : Fin m)
    (x : Word.MachineState G m) (a : Word.Symbol G m) (y : Word.MachineState G m) :
    (Word.machine G i).priority x a y ≤ 1 + G.lo + G.width := by
  cases x <;> cases y <;> first
  | exact Nat.zero_le _
  | exact (show 1 ≤ 1 + G.lo + G.width by omega)
  | rename_i f g
    change G.lo + f.offer.2.val ≤ 1 + G.lo + G.width
    omega

theorem word_top (G : Game) : Sharp.B.top (W G) ≤ 1 + G.lo + G.width := by
  apply top_le
  intro i w j
  let B := Word.tester G (0 : Fin (Cost.size G))
  exact machine_color G (0 : Fin (Cost.size G)) (B.states.read i).1
    ((Word.letters G (Cost.size G)).read w) (B.states.read j).1

end Pilot.Finite

#print axioms Pilot.Finite.word_states
#print axioms Pilot.Finite.word_counters
#print axioms Pilot.Finite.word_top
#print axioms Pilot.Finite.rows_len

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Finite.word_states,
                ``Pilot.Finite.word_counters,
                ``Pilot.Finite.word_top,
                ``Pilot.Finite.rows_len] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
