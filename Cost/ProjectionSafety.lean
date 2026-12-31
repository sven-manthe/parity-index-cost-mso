import Cost.Projection
import Cost.MachineDecode
import Index.Limit.Regular

namespace Cost.Projection
open Index Index.Factor
open Cost.Machine.Shape

variable {α : Type} [DecidableEq α]

def numInput (symbols : Listing α) (t : Full α) : InputTree (alphabet symbols).elems.length :=
  fun a => (alphabet symbols).code (t a)

def rawInput (symbols : Listing α) (t : InputTree (alphabet symbols).elems.length) : Full α :=
  fun a => (alphabet symbols).read (t a)

theorem raw_num (symbols : Listing α) (t : Full α) : rawInput symbols (numInput symbols t) = t :=
  funext fun _ => Listing.read_code _ _

/-- Turn the typed two-direction safety checks into a numeric
deterministic tree automaton with an always-even state priority. -/
abbrev safetyAut (symbols : Listing α) (A : Safety α) : Aut (alphabet symbols).elems.length :=
  letI : DecidableEq A.S := A.eq
  { states := A.states.elems.length
    initial := fun q => decide (q = A.states.code A.init)
    priority := fun _ => 0
    delta := fun x q l r =>
      let a := (alphabet symbols).read x
      let s := A.states.read q
      A.check s a && decide (l = A.states.code (A.next s a false) ∧ r = A.states.code (A.next s a true)) }

omit [DecidableEq α] in
theorem safetyAut_iff (symbols : Listing α) (A : Safety α)
    (t : InputTree (alphabet symbols).elems.length) :
    (safetyAut symbols A).accepts t ↔ A.Accepts (rawInput symbols t) := by
  letI : DecidableEq A.S := A.eq
  let raw := rawInput symbols t
  let ρ (u : List Bool) := A.states.code (A.state raw u)
  constructor
  · rintro ⟨q,⟨init,step⟩,_⟩
    have same (u : List Bool) : q u = ρ u := by
      induction u using snoc_induction with
      | root => exact of_decide_eq_true init
      | child u d ih =>
        have leg := (Bool.and_eq_true_iff.mp (step u)).2
        have h := of_decide_eq_true leg
        cases d
        · have h := h.1
          change q (u ++ [false]) = A.states.code (A.next (A.states.read (q u)) (raw u) false) at h
          rw [ih,show A.states.read (ρ u) = A.state raw u from Listing.read_code _ _] at h
          simpa only [ρ,Safety.state_child] using h
        · have h := h.2
          change q (u ++ [true]) = A.states.code (A.next (A.states.read (q u)) (raw u) true) at h
          rw [ih,show A.states.read (ρ u) = A.state raw u from Listing.read_code _ _] at h
          simpa only [ρ,Safety.state_child] using h
    intro u
    have h := (Bool.and_eq_true_iff.mp (step u)).1
    change A.check (A.states.read (q u)) (raw u) = true at h
    simpa [same,ρ] using h
  · intro ok
    refine ⟨ρ,⟨decide_eq_true rfl,?_⟩,fun _ => ⟨0,rfl,?_,0,?_⟩⟩
    · intro u
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,decide_eq_true ⟨?_,?_⟩⟩
      · change A.check (A.states.read (ρ u)) (raw u) = true
        simpa [ρ] using ok u
      · change ρ (u ++ [false]) = A.states.code (A.next (A.states.read (ρ u)) (raw u) false)
        simp only [ρ,Listing.read_code,Safety.state_child]
      · change ρ (u ++ [true]) = A.states.code (A.next (A.states.read (ρ u)) (raw u) true)
        simp only [ρ,Listing.read_code,Safety.state_child]
    · exact fun n => ⟨n,Nat.le_refl _,rfl⟩
    · exact fun _ _ => Nat.le_refl _

/-- A finite congruence on addresses yields a numerical tree
generator. Unused states can use any representative. -/
theorem generated_of_congruence {n : Nat} {t : InputTree n} {S : Type} (ls : Listing S)
    (state : List Bool → S)
    (agree : ∀ a b, state a = state b →
      t a = t b ∧ ∀ d, state (a ++ [d]) = state (b ++ [d])) :
    Generated t ls.elems.length := by
  classical
  let rep (s : S) := if h : ∃ a, state a = s then h.choose else []
  have hrep {s : S} (h : ∃ a, state a = s) : state (rep s) = s := by
    unfold rep
    rw [dite_eq_left h]
    exact h.choose_spec
  let step (q : ls.Id) (d : Bool) := ls.code (state (rep (ls.read q) ++ [d]))
  let root := ls.code (state [])
  have run (a : List Bool) : ls.read (a.foldl step root) = state a := by
    induction a using snoc_induction with
    | root => exact ls.read_code _
    | child a d ih =>
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
      change ls.read (ls.code (state (rep (ls.read (a.foldl step root)) ++ [d]))) = _
      rw [Listing.read_code,ih]
      exact (agree _ _ (hrep ⟨a,rfl⟩)).2 d
  exact ⟨root,step,fun q => t (rep (ls.read q)),fun a => by
    dsimp only
    rw [run]
    exact (agree _ _ (hrep ⟨a,rfl⟩)).1⟩

end Cost.Projection
