import Index.Limit.Regular
import Index.Guide.Complement

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l : Nat}

/-- A finite description with one whole move at each node. -/
structure Whole (l : Nat) where
  Q : Type
  U : Type
  states : Listing Q
  moves : Listing U
  eq : DecidableEq Q
  eqU : DecidableEq U
  initial : Q → Bool
  legal : Q → Fin l → U → Bool
  next : Q → Fin l → U → Bool → Q
  priority : Q → Nat

namespace Whole
variable (F : Whole l)

def accepts (t : InputTree l) :=
  ∃ (q : Addr → F.Q) (u : Addr → F.U),
    F.initial (q []) ∧ (∀ a, F.legal (q a) (t a) (u a)) ∧
    (∀ a d, q (a++[d]) = F.next (q a) (t a) (u a) d) ∧
    ∀ δ : Word.Ray, MaxEven (fun i => F.priority (q (pref δ i)))

def rows : Listing (F.Q × F.U) := F.states.prod F.moves

def automaton : Aut l :=
  letI := F.eq
  { states := F.rows.elems.length
    initial i := F.initial (F.rows.read i).1
    priority i := F.priority (F.rows.read i).1
    delta a s x y :=
      let (q,u) := F.rows.read s
      F.legal q a u && decide ((F.rows.read x).1 = F.next q a u false) &&
        decide ((F.rows.read y).1 = F.next q a u true) }

theorem automaton_iff (t : InputTree l) : F.automaton.accepts t ↔ F.accepts t := by
  letI := F.eq
  letI := F.eqU
  constructor
  · rintro ⟨ρ,⟨init,leg⟩,fair⟩
    have row (a : Addr) := (Bool.and_eq_true_iff.mp (leg a))
    refine ⟨fun a => (F.rows.read (ρ a)).1,fun a => (F.rows.read (ρ a)).2,init,
      fun a => (Bool.and_eq_true_iff.mp (row a).1).1,fun a d => ?_,fair⟩
    cases d
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp (row a).1).2
    · exact of_decide_eq_true (row a).2
  · rintro ⟨q,u,init,leg,next,fair⟩
    let ρ (a : Addr) := F.rows.code (q a,u a)
    refine ⟨ρ,⟨?_,?_⟩,?_⟩
    · simpa [ρ,automaton] using init
    · intro a
      simp [ρ,automaton,leg a,next a]
    · intro δ
      simpa [ρ,automaton] using fair δ

end Whole

/-- Project any finite hidden alphabet using a fiber of allowed labels. -/
def projectAut {m : Nat} (A : Aut m) (allowed : Fin l → Fin m → Bool) : Aut l where
  states := A.states
  initial := A.initial
  priority := A.priority
  delta a q x y := (List.finRange m).any (fun b => allowed a b && A.delta b q x y)

theorem projectAut_iff {m : Nat} (A : Aut m) (allowed : Fin l → Fin m → Bool) (t : InputTree l) :
    (projectAut A allowed).accepts t ↔
      ∃ s : InputTree m, (∀ a, allowed (t a) (s a)) ∧ A.accepts s := by
  constructor
  · rintro ⟨q,⟨start,leg⟩,fair⟩
    have ex (a : Addr) : ∃ b, allowed (t a) b ∧ A.delta b (q a) (q (a++[false])) (q (a++[true])) := by
      have ⟨b,_,h⟩ := List.any_eq_true.mp (leg a)
      exact ⟨b,Bool.and_eq_true_iff.mp h⟩
    obtain ⟨s,hs⟩ := Classical.axiomOfChoice ex
    exact ⟨s,fun a => (hs a).1,q,⟨start,fun a => (hs a).2⟩,fair⟩
  · rintro ⟨s,hs,q,⟨start,leg⟩,fair⟩
    exact ⟨q,⟨start,fun a => List.any_eq_true.mpr ⟨s a,List.mem_finRange _,
      Bool.and_eq_true_iff.mpr ⟨hs a,leg a⟩⟩⟩,fair⟩

def everyTree (l : Nat) : Aut l where
  states := 1
  initial _ := true
  priority _ := 0
  delta _ _ _ _ := true

theorem everyTree_iff (t : InputTree l) : (everyTree l).accepts t :=
  ⟨fun _ => (0 : Fin 1),⟨rfl,fun _ => rfl⟩,fun _ => ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,by simp [everyTree]⟩⟩

def inhabitedTree (A : Aut l) : Bool :=
  !(Limit.trees.adapt.test (everyTree l).free (guard A))

theorem inhabitedTree_iff (A : Aut l) : inhabitedTree A = true ↔ ∃ t, A.accepts t := by
  rw [inhabitedTree,Bool.not_eq_true',Bool.eq_false_iff]
  change ¬ (Limit.trees.adapt.test (everyTree l).free (guard A) = true) ↔ _
  rw [guard_test]
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    exact no ⟨0,fun t h => (none ⟨t,h⟩).elim⟩
  · rintro ⟨t,h⟩ ⟨k,cap⟩
    exact cap t h (((everyTree l).free_iff t k).mpr (everyTree_iff t))

theorem regular_basis (A : Aut l) (nonempty : ∃ t, A.accepts t) :
    ∃ (t : InputTree l) (n : Nat), A.accepts t ∧ Generated t n := by
  have yes := (inhabitedTree_iff A).mpr nonempty
  have no : Limit.trees.adapt.test (everyTree l).free (guard A) = false :=
    (Bool.not_eq_true' _).mp yes
  obtain ⟨_,many⟩ := Limit.regular_witness (everyTree l).free A no
  obtain ⟨t,accept,_,reg⟩ := many 0
  exact ⟨t,_,accept,reg⟩

end Cost.Prefix
