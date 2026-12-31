import Cost.MachineBinary

/-! The varying unary test in the five-set corollary. Every other
test of the safety automaton can be fixed. The unary syntax below is
the fragment using the main successor. Its interpretation binds a
fresh neighbor at each step, alternating two first-order names. -/
namespace Cost.Machine.Shape
open Row Row.Binary

inductive UnaryFormula where
  | finish
  | pos
  | one
  | neg (a : UnaryFormula)
  | conj (a b : UnaryFormula)
  | disj (a b : UnaryFormula)
  | next (a : UnaryFormula)
deriving DecidableEq

namespace UnaryFormula
variable {α C : Type} (M : System α C) (t : Full α)

def eval : UnaryFormula → Address → Prop
  | .finish,u => t u = .finish
  | .pos,u => IsCell t u
  | .one,u => ∃ b f pair, t u = .cell b f pair ∧ M.first pair.2.1 = true
  | .neg a,u => ¬ eval a u
  | .conj a b,u => eval a u ∧ eval b u
  | .disj a b,u => eval a u ∨ eval b u
  | .next a,u => ∃ v, v = u ++ [false] ∧ eval a v

def base := disj finish (conj pos (neg one))
def context (a : UnaryFormula) := disj finish (conj pos (conj one (next a)))

def test : Nat → UnaryFormula
  | 0 => base
  | x+1 => context (test x)

def Extra (x : Nat) :=
  ∀ u, t u = .row true → eval M t (test x) (u ++ [false])

variable {M t} {T : Tree (α × Bool)} {a : Addr → Bool} {r : Addr}
  {u : Address} {h : Nat}

theorem one_iff (atU : node T u = .row r) (lt : h < T.len r) :
    eval M (encode T a) one (along u h) ↔ M.first (T.top r h).1 = true := by
  rw [eval,encode,cell_at atU _ (Nat.le_of_lt lt),emit,ite_eq_left lt]
  constructor
  · rintro ⟨_,_,_,eq,yes⟩
    cases eq; exact yes
  · exact fun yes => ⟨_,_,_,rfl,yes⟩

theorem test_iff (atU : node T u = .row r) (le : h ≤ T.len r) (x : Nat) :
    eval M (encode T a) (test x) (along u h) ↔
      ∀ i ≤ x, h+i < T.len r → M.first (T.top r (h+i)).1 = decide (i < x) := by
  induction x generalizing h with
  | zero =>
    rw [test,base,eval,eval,eval,eval,eval,finish_iff atU,inside_iff atU]
    rcases Nat.lt_or_eq_of_le le with lt|eq
    · simp [one_iff atU lt,Nat.ne_of_lt lt,lt]
    · simp [eq]
  | succ x ih =>
    change (encode T a (along u h) = .finish ∨ IsCell (encode T a) (along u h) ∧
      eval M (encode T a) one (along u h) ∧
      ∃ v, v = along u h ++ [false] ∧ eval M (encode T a) (test x) v) ↔ _
    rw [finish_iff atU,inside_iff atU]
    rcases Nat.lt_or_eq_of_le le with lt|eq
    · rw [one_iff atU lt,← along_succ]
      simp only [exists_eq_left,ih lt,Nat.ne_of_lt lt,false_or,lt,true_and]
      constructor
      · rintro ⟨first,tail⟩ (_|i) le inside
        · exact first
        · rw [show h+i.succ = h+1+i by omega] at inside ⊢
          simpa using tail i (by omega) inside
      · intro all
        refine ⟨by simpa using all 0 (by omega) lt,fun i hi inside => ?_⟩
        have eq : h+i.succ = h+1+i := by omega
        simpa [eq] using all (i+1) (by omega) (by omega)
    · simp [eq]; intro i hi impossible; omega

theorem extra_iff (M : System α C) (T : Tree (α × Bool)) (a : Addr → Bool) (x : Nat) :
    Extra M (encode T a) x ↔ ∀ r, Live T r → a r = true →
      ∀ i ≤ x, i < T.len r → M.first (T.top r i).1 = decide (i < x) := by
  constructor
  · intro test r live res
    have row := address_row live
    have ok := test _ (by simp [encode,row,emit,res] :
      encode T a (rowAt r) = .row true)
    simpa using (test_iff row (Nat.zero_le _) x).mp ok
  · intro bits u row
    obtain ⟨r,atU⟩ := row_of_encoded ⟨true,row⟩
    have live := reached T u
    rw [atU] at live
    have res : a r = true := by simpa [encode,atU,emit] using row
    exact (test_iff atU (Nat.zero_le _) x).mpr (by simpa using bits r live res)

end UnaryFormula

def relaxed : Scanner (Bool × Bool) :=
  (Unary.free.pull Prod.fst).both ((Unary.fixed 0).pull Prod.snd)

def secondZero : Inputs := fun _ j => j = 0

theorem relaxed_iff : Paired secondZero relaxed := by
  intro w L
  rw [relaxed,Scanner.both_iff,Scanner.pull_iff,Scanner.pull_iff,Unary.free_iff,Unary.fixed_iff]
  constructor
  · rintro ⟨⟨x,a⟩,b⟩
    exact ⟨x,0,rfl,fun i h => Prod.ext (a i h) (b i h)⟩
  · rintro ⟨x,_,rfl,eq⟩
    exact ⟨⟨x,fun i h => congrArg Prod.fst (eq i h)⟩,fun i h => congrArg Prod.snd (eq i h)⟩

variable (p : List Pilot.Op) (m : Nat)

theorem recognizes_relaxed : Recognizes (TM.system p m) (TM.row p m relaxed) secondZero :=
  TM.scanned_iff p m relaxed_iff

theorem adjust_first {v : Track (TM.Letter p m)} {x y L : Nat}
    (init : Initial (TM.system p m) y 0 L v)
    (test : ∀ i ≤ x, i < L → (TM.system p m).first (v i).1 = decide (i < x)) :
    Initial (TM.system p m) x 0 L v := by
  have prefixEq (i : Nat) (ix : i ≤ x) (il : i < L) : i < y ↔ i < x := by
    have eq := test i ix il
    change (TM.system p m).first (Machine.data v i) = _ at eq
    rw [init i il,(TM.system p m).init_first] at eq
    simpa using Bool.eq_iff_iff.mp eq
  intro i il
  have eq : i < y ↔ i < x := by
    by_cases ix : i ≤ x
    · exact prefixEq i ix il
    · have := prefixEq x (Nat.le_refl _) (by omega)
      omega
  rw [init i il]
  change TM.column p m (TM.start p m y 0) i = TM.column p m (TM.start p m x 0) i
  simp only [TM.column_start,eq]

theorem domain_context (x : Nat) (T : Tree (TM.Letter p m × Bool)) (a : Addr → Bool) :
    Domain (TM.system p m) T a (singleton x) ↔
      Domain (TM.system p m) T a secondZero ∧ UnaryFormula.Extra (TM.system p m) (encode T a) x := by
  rw [UnaryFormula.extra_iff]
  constructor
  · intro dom
    refine ⟨⟨dom.root,fun r l => ?_⟩,?_⟩
    · have ok := dom.rows _ l
      refine ⟨ok.active,?_,ok.ordinary⟩
      intro yes
      obtain ⟨u,v,y,j,first,init⟩ := ok.restart yes
      exact ⟨u,v,y,j,first.2,init⟩
    · intro r l res i _ il
      obtain ⟨_,_,_,_,⟨rfl,rfl⟩,init⟩ := (dom.rows _ l).restart res
      rw [← (TM.system p m).init_first]
      exact congrArg (TM.system p m).first (init i il)
  · rintro ⟨dom,test⟩
    refine ⟨dom.root,fun r l => ?_⟩
    have ok := dom.rows _ l
    refine ⟨ok.active,?_,ok.ordinary⟩
    intro yes
    obtain ⟨u,v,y,_,rfl,init⟩ := ok.restart yes
    exact ⟨u,v,x,0,⟨rfl,rfl⟩,adjust_first p m init (test r l yes)⟩

theorem safety_context (x : Nat) (t : Full (TM.Letter p m)) (g : RawGuard t) :
    (safety (singles p m x)).Accepts t ↔
      (safety (TM.row p m relaxed)).Accepts t ∧ UnaryFormula.Extra (TM.system p m) t x := by
  obtain ⟨T,a,loc,rfl⟩ := (structural_iff t).mp ⟨g.1,g.2.1⟩
  rw [encode_safety _ loc,encode_safety _ loc,recognizes_single p m x,
    recognizes_relaxed p m,domain_context p m]

def ContextSentence (x : Nat) :=
  ∃ b, ∀ t : Full (TM.Letter p m), ∃ X : Deco, ∀ U, ∃ Z,
    ((safety (TM.row p m relaxed)).Accepts t ∧
      UnaryFormula.Extra (TM.system p m) t x ∧ RawGuard t →
      Legal (parse t) X ∧ (Game.Valid (joint (parse t) X) U →
        Game.PathWitness (joint (parse t) X) U start Z)) ∧ AtMost Z b

theorem context_eq : ContextSentence p m = Bounded p m := by
  have eq (x : Nat) (t : Full (TM.Letter p m)) :
      ((safety (TM.row p m relaxed)).Accepts t ∧
        UnaryFormula.Extra (TM.system p m) t x ∧ RawGuard t) ↔
      ((safety (singles p m x)).Accepts t ∧ RawGuard t) := by
    by_cases g : RawGuard t
    · simp [g,safety_context p m x t g]
    · simp [g]
  funext x
  simp only [ContextSentence,Bounded,Four,eq]

theorem context_complete :
    ∃ (p : List Pilot.Op) (m : Nat), Complete SigmaOne (ContextSentence p m) ∧
      ¬ DecidableProblem (ContextSentence p m) := by
  obtain ⟨p,m,_,comp,_,_,undec,_⟩ := binary_complete
  exact ⟨p,m,by rw [context_eq]; exact comp,by rw [context_eq]; exact undec⟩

end Cost.Machine.Shape
