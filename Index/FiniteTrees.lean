import Index.Domination
import Index.Numbering

/-! Compile S tree descriptions to finite numerical tables. The legal
moves at a node pass the test for both directions. Priorities and
instructions sit on edges. -/
namespace Index
open Factor

structure TreeTable (l : Nat) where
  states : Nat
  moves : Nat
  counters : Nat
  start : Fin states
  legal : Fin states → Fin l → Fin moves → Bool → Bool
  next : Fin states → Fin l → Fin moves → Bool → Fin states
  priority : Fin states → Fin l → Fin moves → Bool → Nat
  action : Fin states → Fin l → Fin moves → Bool → Fin counters → SOp

variable {l : Nat}

def TreeTable.machine (T : TreeTable l) : STree l where
  Q := Fin T.states
  M := Fin T.moves
  C := Fin T.counters
  states := .fin _
  moves := .fin _
  counters := .fin _
  stateEq := inferInstance
  start := T.start
  legal := T.legal
  next := T.next
  priority := T.priority
  action := T.action

structure TreeAlgorithm where
  test : {n : Nat} → TreeTable n → BTree n → Bool
  correct : ∀ {n : Nat} (T : TreeTable n) (B : BTree n),
    test T B = true ↔ Dominated T.machine B

namespace STree
variable (T : STree l)
def tabulate : TreeTable l :=
  let _ := T.stateEq
  { states := T.states.elems.length
    moves := T.moves.elems.length
    counters := T.counters.elems.length
    start := T.states.code T.start
    legal i a m := T.legal (T.states.read i) a (T.moves.read m)
    next i a m d := T.states.code (T.next (T.states.read i) a (T.moves.read m) d)
    priority i a m := T.priority (T.states.read i) a (T.moves.read m)
    action i a m d c := T.action (T.states.read i) a (T.moves.read m) d (T.counters.read c) }

variable (t : InputTree l) (ρ : Addr → T.moves.Id) (δ : Word.Ray)

theorem tabulate_state (i : Nat) :
    T.states.read (T.tabulate.machine.rayState t ρ δ i) =
    T.rayState t (fun a => T.moves.read (ρ a)) δ i := by
  let _ := T.stateEq
  induction i with
  | zero => exact T.states.read_code T.start
  | succ i ih =>
    erw [rayState,rayState]
    exact (T.states.read_code _).trans (congrArg
      (fun q => T.next q (t (Odd.pref δ i)) (T.moves.read (ρ (Odd.pref δ i))) (δ i)) ih)

theorem tabulate_ray (k : Nat) :
    T.tabulate.machine.rayHigh t ρ δ k ↔
    T.rayHigh t (fun a => T.moves.read (ρ a)) δ k := by
  dsimp only [rayHigh]
  let q := T.tabulate.machine.rayState t ρ δ
  let a := Odd.pref δ
  let u := fun i => T.moves.read (ρ (a i))
  change ((∀ i, T.legal (T.states.read (q i)) (t (a i)) (u i) (δ i) = true) ∧
    MaxEven (fun i => T.priority (T.states.read (q i)) (t (a i)) (u i) (δ i)) ∧
    ∀ c : T.counters.Id, ∀ i,
      T.action (T.states.read (q i)) (t (a i)) (u i) (δ i) (T.counters.read c) = .checkReset →
      k < sCount (fun j => T.action (T.states.read (q j)) (t (a j)) (u j) (δ j)
        (T.counters.read c)) i) ↔ _
  simp only [q,tabulate_state]
  constructor
  · rintro ⟨leg,par,high⟩
    refine ⟨leg,par,?_⟩
    intro c
    obtain ⟨j,rfl⟩ := T.counters.onto c
    exact high j
  · rintro ⟨leg,par,high⟩
    exact ⟨leg,par,fun j => high (T.counters.read j)⟩

theorem tabulate_iff (k : Nat) : T.tabulate.machine.high t k ↔ T.high t k := by
  constructor
  · rintro ⟨u,ok⟩
    exact ⟨_,fun δ => (T.tabulate_ray t u δ k).mp (ok δ)⟩
  · rintro ⟨u,ok⟩
    obtain ⟨v,hv⟩ := Classical.axiomOfChoice (fun a => T.moves.onto (u a))
    have same : (fun a => T.moves.read (v a)) = u := funext hv
    refine ⟨v,fun δ => (T.tabulate_ray t v δ k).mpr ?_⟩
    rw [same]
    exact ok δ
end STree

def TreeAlgorithm.adapt (A : TreeAlgorithm) : Domination where
  test T := A.test T.tabulate
  correct T B := by simp only [A.correct,Dominated,STree.tabulate_iff]

end Index
