import Index.WordConversion

/-! The right-hand B operand can be an ordinary parity recognizer.
With no checks its value is zero on its language and infinite elsewhere. -/
namespace Index
open Factor

/-- B tree automata with an unambiguous counter instruction on
each edge of a chosen whole transition. Only the zero-counter case
is needed for the reduction. -/
structure BTree (l : Nat) where
  skeleton : Aut l
  counters : Nat
  action : Fin l → skeleton.Q → skeleton.Q → skeleton.Q → Bool → Fin counters → BOp

variable {l : Nat}

def BTree.low (B : BTree l) (t : InputTree l) (h : Nat) :=
  ∃ ρ, B.skeleton.Accepting t ρ ∧
    ∀ (δ : Word.Ray) c n, bCount (fun i =>
      let a := Odd.pref δ i
      B.action (t a) (ρ a) (ρ (a++[false])) (ρ (a++[true])) (δ i) c) n ≤ h

def Dominated (S : STree l) (B : BTree l) :=
  ∀ b, ∃ k, ∀ t, B.low t b → ¬ S.high t k

structure Domination where
  test : {l : Nat} → STree l → BTree l → Bool
  correct : ∀ {l : Nat} (S : STree l) (B : BTree l), test S B = true ↔ Dominated S B

def guard (A : Aut l) : BTree l := ⟨A,0,fun _ _ _ _ _ => Fin.elim0⟩

theorem guard_iff (A : Aut l) (t : InputTree l) (h : Nat) :
    (guard A).low t h ↔ A.accepts t :=
  ⟨fun ⟨ρ,acc,_⟩ => ⟨ρ,acc⟩,fun ⟨ρ,acc⟩ => ⟨ρ,acc,fun _ c => Fin.elim0 c⟩⟩

theorem guard_test (D : Domination) (S : STree l) (X : Aut l) :
    D.test S (guard X) = true ↔ ∃ k, ∀ t, X.accepts t → ¬S.high t k := by
  rw [D.correct]
  simp only [Dominated,guard_iff,forall_const]

namespace Factor

def rootCost (W : WordConversion) (G : Game) (p : Fin G.states) :=
  liftTree G p (Word.translated W G (0 : Fin (Cost.size G)))

def rootBounded (G : Game) (p : Fin G.states) (X : Aut G.letters) :=
  ∃ h, ∀ t : Tree G, X.accepts t → EveWins t ([],p) h

/-- No regularity requirement on the underlying marked domains
enters the word comparison. Here instantiate it at one initial state. -/
theorem root_iff (W : WordConversion) (G : Game) (p : Fin G.states) (X : Aut G.letters) :
    rootBounded G p X ↔ ∃ k, ∀ t, X.accepts t → ¬(rootCost W G p).high t k := by
  let R : Pos G → Prop := fun x => x = ([],p)
  let D : Tree G → (Pos G → Prop) → Prop := fun t P => X.accepts t ∧ P = R
  let S := Word.translated W G (0 : Fin (Cost.size G))
  have lift := Cost.lifted_iff (H := S.high) (Word.translated_spec W G 0) D
  have eq (t : Tree G) (k : Nat) :
      ¬(rootCost W G p).high t k ↔ Cost.treeCap S.high t R k := by
    rw [rootCost,liftTree_high,Classical.not_not]
  constructor
  · rintro ⟨h,ok⟩
    have low : ∀ t P, D t P → Cost.gameCap t P h := by
      rintro t P ⟨acc,rfl⟩
      exact ⟨_,rfl,ok t acc⟩
    obtain ⟨k,hi⟩ := lift.mp ⟨h,low⟩
    exact ⟨k,fun t acc => (eq t k).mpr (hi t R ⟨acc,rfl⟩)⟩
  · rintro ⟨k,hi⟩
    have low : ∀ t P, D t P → Cost.treeCap S.high t P k := by
      rintro t P ⟨acc,rfl⟩
      exact (eq t k).mp (hi t acc)
    obtain ⟨h,ok⟩ := lift.mpr ⟨k,low⟩
    refine ⟨h,fun t acc => ?_⟩
    obtain ⟨x,hx,w⟩ := ok t R ⟨acc,rfl⟩
    exact (show x = ([],p) from hx) ▸ w

def bounded (W : WordConversion) (D : Domination) (G : Game)
    (p : Fin G.states) (X : Aut G.letters) :=
  D.test (rootCost W G p) (guard X)

theorem bounded_iff (W : WordConversion) (D : Domination) (G : Game)
    (p : Fin G.states) (X : Aut G.letters) :
    bounded W D G p X = true ↔ rootBounded G p X :=
  (guard_test D _ X).trans (root_iff W G p X).symm
end Factor
end Index
