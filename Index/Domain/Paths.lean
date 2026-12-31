import Index.Automaton
import Index.Lineage

/-! The two path decompositions used for the positive implications
of Appendix B. Work after trimming. The finite predicate V designates
variable states, and T lists the retained state triples. -/
namespace Index.Domain
open Factor Round
variable {n : Nat}
abbrev Triple (n : Nat) := Fin n → Fin n → Fin n → Prop

structure Schema (n : Nat) where
  T : Triple n
  V : Fin n → Prop
  color : Fin n → Nat

namespace Schema
variable (P : Schema n)

def Edge (x y : Fin n) :=
  P.V x ∧ P.V y ∧ ∃ z, P.T x y z ∨ P.T x z y

inductive Reach : Fin n → Fin n → Prop
  | refl (x) : Reach x x
  | step {x y z} : Edge P x y → Reach y z → Reach x z

/-- The first edge and the last copy of the source are distinguished.
The maximum includes the former's source, and excludes the final copy. -/
def Even (x y : Fin n) :=
  ∃ (q : Nat → Fin n) (i j e : Nat), i < j ∧ q i = x ∧ q (i+1) = y ∧ q j = x ∧
    e % 2 = 0 ∧ (∃ h, i ≤ h ∧ h < j ∧ P.color (q h) = e) ∧
    ∀ h, i ≤ h → h < j → P.Edge (q h) (q (h+1)) ∧ P.color (q h) ≤ e

def NoDouble :=
  ∀ x l r, P.T x l r → P.Even x l → ¬P.Even x r

def NoMixed :=
  ∀ x l r, P.T x l r →
    (P.Even x l → P.V r → ¬P.Reach r x) ∧ (P.Even x r → P.V l → ¬P.Reach l x)

theorem eventually_even (q : Nat → Fin n)
    (edge : ∀ i, P.Edge (q i) (q (i+1))) (good : MaxEven (fun i => P.color (q i))) :
    Eventually (fun i => P.Even (q i) (q (i+1))) := by
  apply Classical.byContradiction
  intro no
  have bad : Often (fun i => ¬ P.Even (q i) (q (i+1))) := by
    simpa [Eventually,Often] using no
  obtain ⟨x,_,often⟩ := Selection.often_finite (xs := List.finRange n)
    (p := fun x i => q i = x ∧ ¬ P.Even x (q (i+1))) (by
      intro N
      obtain ⟨i,h,b⟩ := bad N
      exact ⟨i,h,_,List.mem_finRange _,rfl,b⟩)
  obtain ⟨e,par,recurs,N,le⟩ := good
  obtain ⟨i,hi,eq,absent⟩ := often N
  obtain ⟨h,hh,atH⟩ := recurs i
  obtain ⟨j,hj,endEq,_⟩ := often (h+1)
  exact absent ⟨q,i,j,e,by omega,eq,rfl,endEq,par,⟨h,hh,by omega,atH⟩,
    fun k hk _ => ⟨edge k,le k (by omega)⟩⟩

abbrev Run (n : Nat) := Addr → Fin n
def Legal (ρ : Run n) := ∀ a, P.T (ρ a) (ρ (a++[false])) (ρ (a++[true]))
def Accept (ρ : Run n) := ∀ d : Word.Ray, MaxEven (fun i => P.color (ρ (Odd.pref d i)))

theorem along {ρ : Run n} (leg : P.Legal ρ) (acc : P.Accept ρ) (d : Word.Ray)
    (v : ∀ i, P.V (ρ (Odd.pref d i))) :
    Eventually (fun i => P.Even (ρ (Odd.pref d i)) (ρ (Odd.pref d i ++ [d i]))) := by
  have e (i) : P.Edge (ρ (Odd.pref d i)) (ρ (Odd.pref d (i+1))) := by
    refine ⟨v _,v _,?_⟩
    rw [Odd.pref_succ]
    cases d i
    · exact ⟨_,.inl (leg _)⟩
    · exact ⟨_,.inr (leg _)⟩
  simpa only [Odd.pref_succ] using P.eventually_even (fun i => ρ (Odd.pref d i)) e (acc d)

/-- One choice for each retained transition works on every accepted
run. The two directions are distinguished even when the states agree. -/
theorem marked_paths (hyp : P.NoDouble) :
    ∃ mark : Fin n → Fin n → Fin n → Bool, ∀ ρ, P.Legal ρ → P.Accept ρ →
      ∀ d : Word.Ray, (∀ i, P.V (ρ (Odd.pref d i))) →
        Eventually (fun i => let a := Odd.pref d i
          d i = mark (ρ a) (ρ (a++[false])) (ρ (a++[true]))) := by
  classical
  refine ⟨fun x _ r => decide (P.Even x r),?_⟩
  intro ρ legal acc d v
  obtain ⟨N,ok⟩ := P.along legal acc d v
  refine ⟨N,fun i hi => ?_⟩
  have e := ok i hi
  dsimp only at e ⊢
  cases h : d i <;> rw [h] at e
  · exact (decide_eq_false (hyp _ _ _ (legal _) e)).symm
  · exact (decide_eq_true e).symm
end Schema


def Fork (C : Addr → Prop) (a : Addr) := C (a++[false]) ∧ C (a++[true])

private def Deep (C : Addr → Prop) (a : Addr) :=
  ∀ k, ∃ w : Addr, k ≤ w.length ∧ Fork C (a++w)

private theorem child {C : Addr → Prop} {a} (h : Deep C a) : ∃ d, Deep C (a++[d]) := by
  by_cases some : Deep C (a++[false])
  · exact ⟨false,some⟩
  refine ⟨true,?_⟩
  simp only [Deep,Classical.not_forall,not_exists,not_and] at some
  obtain ⟨k,small⟩ := some
  intro j
  obtain ⟨w,ge,f⟩ := h (max k j + 1)
  cases w with
  | nil => simp at ge
  | cons d w =>
    simp only [List.length_cons] at ge
    cases d
    · exact False.elim (small w (by omega) (by simpa using f))
    · exact ⟨w,by omega,by simpa using f⟩

/-- A prefix-closed binary subtree in which every infinite branch
eventually avoids forks has a finite prefix containing all its forks. -/
theorem fork_bound (C : Addr → Prop) (down : ∀ a w, C (a++w) → C a)
    (tail : ∀ d : Word.Ray, (∀ i, C (Odd.pref d i)) →
      Eventually (fun i => ¬Fork C (Odd.pref d i))) :
    ∃ k, ∀ a, k ≤ List.length a → ¬Fork C a := by
  classical
  by_cases deep : Deep C []
  · let A := {a // Deep C a}
    let bit (a : A) := Classical.choose (child a.property)
    let step (a : A) : A := ⟨_,Classical.choose_spec (child a.property)⟩
    let seq := Nat.rec (motive := fun _ => A) ⟨[],deep⟩ (fun _ x => step x)
    let d (i : Nat) := bit (seq i)
    have eq (i) : Odd.pref d i = (seq i).val := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Odd.pref_succ,ih]
    have many (i) : Deep C (Odd.pref d i) := by rw [eq]; exact (seq i).property
    have inC (i) : C (Odd.pref d i) := by
      obtain ⟨w,_,f⟩ := many i 0
      exact down _ _ (down _ _ f.1)
    obtain ⟨N,quiet⟩ := tail d inC
    have absent (w : Addr) (i) (hi : N ≤ i) : ¬Fork C (Odd.pref d i ++ w) := by
      induction w generalizing i with
      | nil => simpa using quiet i hi
      | cons b w ih =>
        intro fork
        have left : C (Odd.pref d i ++ [b]) :=
          down _ w (by simpa using down _ _ fork.1)
        have right := inC (i+1)
        rw [Odd.pref_succ] at right
        have same : b = d i := by
          apply Classical.byContradiction
          intro no
          apply quiet i hi
          cases b <;> cases e : d i <;> rw [e] at right no
          · exact (no rfl).elim
          · exact ⟨left,right⟩
          · exact ⟨right,left⟩
          · exact (no rfl).elim
        apply ih (i+1) (by omega)
        simpa [Odd.pref_succ,same] using fork
    obtain ⟨w,_,f⟩ := many N 0
    exact False.elim (absent w N (Nat.le_refl _) f)
  simpa [Deep] using deep

/-- Below a component entry, the forks in that component have bounded
depth, with a bound that may depend on the accepted run and entry. -/
theorem Schema.finite_forks (P : Schema n) (hyp : P.NoMixed) {ρ : Schema.Run n}
    (leg : P.Legal ρ) (acc : P.Accept ρ) (C : Addr → Prop)
    (down : ∀ a w, C (a++w) → C a)
    (live : ∀ a, C a → P.V (ρ a))
    (component : ∀ a b, C a → C b → P.Reach (ρ a) (ρ b)) :
    ∃ k, ∀ a, k ≤ List.length a → ¬ Fork C a := by
  apply fork_bound C down
  intro d stays
  obtain ⟨N,ok⟩ := P.along leg acc d (fun i => live _ (stays i))
  refine ⟨N,?_⟩
  intro i hi fork
  have e := ok i hi
  dsimp only at e
  have rule := hyp _ _ _ (leg (Odd.pref d i))
  cases h : d i <;> rw [h] at e
  · exact rule.1 e (live _ fork.2) (component _ _ fork.2 (stays i))
  · exact rule.2 e (live _ fork.1) (component _ _ fork.1 (stays i))
end Index.Domain
