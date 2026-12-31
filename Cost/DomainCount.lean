import Cost.DomainCountLoop
import Cost.DomainCountCounter

/-! Appendix B, the co-Büchi row of the universal sublanguage
classification. A failed test provides both an injection of binary
words and a regular sublanguage with no co-Büchi automaton. -/
namespace Index.Domain
open Factor Round
variable {l : Nat} (P : Aut l) {q : P.Q}

namespace Count.Loop
variable {P}

private theorem faithful (s : Bool → Loop P q) (u : Addr)
    (diff : roll (s false).f u ≠ roll (s true).f u)
    (C : WordCode l) (short : u.length < C.clock.width)
    (stem : ∀ w v i, i < C.clock.stem → C.trace w i = C.trace v i)
    (chunk : ∀ w k r, r < C.clock.width →
      C.trace w (C.clock.start k + r) = (s (w k)).f r) : C.Faithful := by
  intro w v eq
  let T := C.clock
  have decode (k : Nat)
      (e : roll (drop (C.trace w) (T.start k)) = roll (drop (C.trace v) (T.start k))) :
      w k = v k := by
    have read (x) : roll (drop (C.trace x) (T.start k)) u = roll (s (x k)).f u :=
      roll_short u (fun i hi => chunk x k i (Nat.lt_of_le_of_lt hi short))
    have same := (read w).symm.trans ((congrFun e u).trans (read v))
    cases a : w k <;> cases b : v k <;> simp [a,b] at same ⊢
    · exact diff same
    · exact diff same.symm
  have tail (k : Nat) :
      roll (drop (C.trace w) (T.start k)) = roll (drop (C.trace v) (T.start k)) := by
    induction k with
    | zero =>
      rw [show T.start 0 = T.stem by simp [Clock.start]]
      exact roll_cancel eq (stem w v)
    | succ k ih =>
      rw [T.start_succ,← drop_drop,← drop_drop]
      apply roll_cancel ih
      intro i hi
      exact (chunk w k i hi).trans (by rw [decode k ih]; exact (chunk v k i hi).symm)
  exact funext fun k => decode k (tail k)

private theorem coded_run (s : Bool → Loop P q) (even : P.priority q % 2 = 0)
    (C : WordCode l) (length : ∀ b, (s b).len = C.clock.width)
    (chunk : ∀ w k r, r < C.clock.width →
      C.trace w (C.clock.start k + r) = (s (w k)).f r) (w : Word.Ray) :
    (fromState P q).accepts (roll (drop (C.trace w) C.clock.stem)) := by
  let T := C.clock
  let p (i : Nat) := (s (w (T.block i))).p ((T.slot i).val-T.stem)
  have state (k r) (lt : r < T.width) :
      p (T.start k+r) = (s (w k)).p r := by
    obtain ⟨a,b⟩ := T.slice k r lt
    simp [p,a,b]
  have first (k) : p (T.start k) = q := (state k 0 T.pos).trans (s _).first
  have start : drop p T.stem 0 = q := by
    simpa [Clock.start,drop] using first 0
  have leg (i) (hi : T.stem ≤ i) :
      Step P (p i) (C.trace w i) (p (i+1)) ∧ P.priority (p i) ≤ P.priority q := by
    rcases T.split i with small|⟨k,r,h,rfl⟩
    · omega
    have lt : r < (s (w k)).len := by rw [length]; exact h
    have step := (s (w k)).leg r lt
    rw [state k r h,chunk w k r h,Nat.add_assoc]
    refine ⟨?_,(s _).bound _ lt⟩
    by_cases next : r+1 < T.width
    · rwa [state _ _ next]
    · have endEq : r+1 = T.width := by omega
      rw [endEq,← T.start_succ,first]
      rw [show r+1 = (s (w k)).len by rw [length]; exact endEq,(s _).last] at step
      exact step
  have fair : MaxEven (fun i => P.priority (drop p T.stem i)) := by
    refine ⟨P.priority q,even,?_,0,fun i _ => (leg _ (Nat.le_add_right _ _)).2⟩
    intro n
    exact ⟨n*T.width,Nat.le_mul_of_pos_right _ T.pos,congrArg P.priority (first n)⟩
  have ok := roll_run P (drop (C.trace w) T.stem) (drop p T.stem)
    (fun i => (leg _ (Nat.le_add_right _ i)).1) fair
  rw [start] at ok
  exact ok

theorem code (keep : retained P q) (even : P.priority q % 2 = 0)
    (many : varies (Recur.machine P q).aut (Recur.root P q)) :
    ∃ C : WordCode l, C.Faithful ∧ ∀ w, P.accepts (C.encode w) := by
  obtain ⟨s,u,length,short,diff⟩ := distinguish many
  obtain ⟨c,fill⟩ := access P keep
  obtain ⟨n,g,reg,head⟩ := stem c ((s false).f 0)
  let T : Clock := ⟨n,(s false).len,(s false).pos⟩
  let frame (b : Bool) (x : T.Slot) :=
    if x.val < n then g x.val else (s b).f (x.val-n)
  have regular (b) (j) : ∃ m, Generated (frame b j).side m := by
    unfold frame
    split
    · exact reg _ (by assumption)
    · apply (s b).regular
      rw [length]
      have h : j.val < n+(s false).len := j.isLt
      omega
  let C : WordCode l := ⟨T,frame,regular,fun b j hj => by simp [frame,show j.val < n from hj]⟩
  have stem (w i) (lt : i < n) : C.trace w i = g i := by
    have e : (T.slot i).val = i := by simp [Clock.slot,T,lt]
    change frame (w (T.block i)) (T.slot i) = _
    simp [frame,e,lt]
  have chunk (w : Word.Ray) (k r) (lt : r < T.width) :
      C.trace w (T.start k + r) = (s (w k)).f r := by
    change frame (w (T.block _)) (T.slot _) = _
    obtain ⟨a,b⟩ := T.slice k r lt
    change (T.slot (T.start k+r)).val = n+r at b
    simp only [frame,a,b,ite_eq_right (show ¬n+r < n by omega),Nat.add_sub_cancel_left]
  refine ⟨C,faithful s u diff C (short false)
    (fun w v i hi => (stem w i hi).trans (stem v i hi).symm) chunk,?_⟩
  intro w
  rw [WordCode.encode,head _ (stem w)]
  obtain ⟨ρ,ok⟩ := coded_run s even C length chunk w
  obtain ⟨σ,acc,_⟩ := fill _ ρ ok
  exact ⟨σ,acc⟩

end Count.Loop
open Count

theorem code_of_failed_test (h : countableTest P = false) :
    ∃ C : WordCode l, C.Faithful ∧ ∀ w, P.accepts (C.encode w) := by
  obtain ⟨_,keep,even,many⟩ := (countableTest_no P).mp h
  exact Loop.code keep even many

theorem countableTest_iff : countableTest P ↔ CountableLanguage P := by
  refine ⟨countable_of_test P,fun small => ?_⟩
  cases h : countableTest P with
  | true => rfl
  | false =>
    obtain ⟨C,inj,sub⟩ := code_of_failed_test P h
    exact False.elim (C.uncountable P inj sub small)

theorem cobuchiTest_iff : countableTest P ↔ Every P 0 1 := by
  refine ⟨cobuchi_of_test P,fun every => ?_⟩
  cases h : countableTest P with
  | true => rfl
  | false =>
    obtain ⟨C,inj,sub⟩ := code_of_failed_test P h
    exact False.elim (C.obstruction P inj sub every)

theorem cobuchi_criterion : Every P 0 1 ↔ CountableLanguage P :=
  (cobuchiTest_iff P).symm.trans (countableTest_iff P)

/-- Direct positive synthesis. First intersect the two parity automata,
then simulate that intersection down to the guessed finite frontier. -/
def cobuchiCompile (A : Aut l) : Aut l :=
  Cut.compile (Recur.bank P).aut (meet P A)

theorem cobuchiCompile_spec (h : countableTest P) (A : Aut l) :
    (cobuchiCompile P A).inside 0 1 ∧
    ∀ t, (cobuchiCompile P A).accepts t ↔ P.accepts t ∧ A.accepts t := by
  refine ⟨Cut.inside _ _,fun t => ?_⟩
  rw [cobuchiCompile,Cut.compile_iff,meet_iff]
  exact and_iff_left_of_imp (fun ok => cut_of_test P h t ok.1)

/-- The proof of failure used a particular image of the word language.
The executable search need not return that same obstruction. -/
def cobuchiObstruction (h : countableTest P = false) : Aut l :=
  (counterexample P 0 1 (fun every =>
    Bool.eq_false_iff.mp h ((cobuchiTest_iff P).mpr every))).val

theorem cobuchiObstruction_spec (h : countableTest P = false) :
    (∀ t, (cobuchiObstruction P h).accepts t → P.accepts t) ∧
    ¬HasIndex (cobuchiObstruction P h) 0 1 :=
  (counterexample P 0 1 (fun every =>
    Bool.eq_false_iff.mp h ((cobuchiTest_iff P).mpr every))).property

end Index.Domain
