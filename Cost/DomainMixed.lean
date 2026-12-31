import Cost.DomainHierarchy

/-! The concrete idle, tick, stop witness of Appendix B. States h,b,c,s
are numbered 0,1,2,3. We check the lower bound directly, without
assuming the pattern theorem for deterministic automata. -/
namespace Index.Domain.Challenge.Mixed
open Factor
open Factor.Odd (pref pref_succ)
open Cost.Prefix (addressRun addressRun_child maxEven_succ)
open Stack

def next (a : Fin 3) (d : Bool) : Fin 4 :=
  if a = 2 then 3 else if d then 2 else if a = 1 then 1 else 0

def color (q : Fin 4) := if q = 3 then 2 else q.val+1

def aut : Aut 3 where
  states := 4
  initial q := decide (q = 0)
  priority := color
  delta a q x y := decide ((q = 3 → a = 2) ∧ x = next a false ∧ y = next a true)

def run (t : InputTree 3) : Addr → Fin 4 :=
  addressRun 0 (fun u _ => next (t u))

theorem child_run (t : InputTree 3) (u) (d) : run t (u++[d]) = next (t u) d :=
  addressRun_child ..

theorem deterministic {t : InputTree 3} {r : aut.Assignment} (h : aut.Legal t r) :
    r = run t := by
  funext u
  induction u using Labeling.snocInd with
  | nil => have eq := h.1; simp only [aut,decide_eq_true_eq] at eq; exact eq
  | snoc u d _ =>
    rw [child_run]
    have eq := h.2 u
    simp only [aut,decide_eq_true_eq] at eq
    cases d; exact eq.2.1; exact eq.2.2

theorem padded {t} (h : aut.Legal t (run t)) (u d) (z : t u = 2) :
    t (u++[d]) = 2 := by
  have eq := h.2 (u++[d])
  simp only [aut,decide_eq_true_eq] at eq
  apply eq.1
  rw [child_run,z]; rfl

theorem restrict {t} (h : aut.accepts t) :
    (∀ u d, t u = 2 → t (u++[d]) = 2) ∧
    ∀ δ : Word.Ray, (∀ i, t (pref δ i) ≠ 2) → ∃ n, ∀ i ≥ n, δ i = false := by
  obtain ⟨r,acc⟩ := h
  rw [deterministic acc.1] at acc
  refine ⟨padded acc.1,fun δ live => ?_⟩
  obtain ⟨c,even,often,N,le⟩ := acc.2 δ
  obtain ⟨i,_,e⟩ := often 0
  change color _ = c at e
  have small : c ≤ 2 := by
    unfold color at e; split at e <;> omega
  refine ⟨N,fun j hj => ?_⟩
  have hit := le (j+1) (by omega)
  change color _ ≤ c at hit
  cases b : δ j
  · rfl
  · rw [pref_succ,child_run,next,ite_eq_right (live j),b] at hit
    exact (Nat.not_lt_of_le small (show 2 < c from hit)).elim

private inductive Shape : List Nat → Prop
  | high (j : Nat) : Shape (List.replicate j 3)
  | low (i j : Nat) : Shape (List.replicate i 1 ++ 2 :: List.replicate j 3)

variable (m : Nat)

private theorem shape (u) : Shape (stack 0 2 m u) := by
  induction u using Labeling.snocInd with
  | nil => simpa [stack,push] using Shape.high (m+1)
  | snoc u d ih =>
    rw [child]
    generalize e : stack 0 2 m u = s at ih ⊢
    cases ih with
    | high j =>
      cases j with
      | zero => cases d <;> exact .high 0
      | succ j =>
        rw [List.replicate_succ]
        cases d
        · exact .low 0 j
        · exact .high 0
    | low i j =>
      cases i with
      | zero =>
        cases d
        · exact .low (m+1) j
        · exact .high j
      | succ i =>
        rw [List.replicate_succ]
        cases d
        · exact .low i j
        · exact .high 0

abbrev p := paint 0 2 m

private theorem left (u) : p m (u++[false]) ≤ 2 := by
  unfold p paint
  rw [child]
  have sh := shape m u
  generalize e : stack 0 2 m u = s at *
  cases sh with
  | high j => cases j <;> simp [List.replicate_succ,step,push]
  | low i j =>
    cases i with
    | zero => simp [step,push,List.replicate_succ]
    | succ i => cases i <;> simp [List.replicate_succ,step,push]

private theorem right (u) (h : p m (u++[true]) ≠ 0) : p m (u++[true]) = 3 := by
  unfold p paint at h ⊢
  rw [child] at h ⊢
  have sh := shape m u
  generalize e : stack 0 2 m u = s at *
  cases sh with
  | high j => cases j <;> simp [List.replicate_succ,step] at h
  | low i j =>
    cases i with
    | zero => cases j <;> simp [List.replicate_succ,step] at h ⊢
    | succ i => simp [List.replicate_succ,step] at h

def word (u : Addr) : Fin 3 :=
  if p m u = 0 then 2 else if p m (u++[false]) = 2 then 1 else 0

def input : InputTree 3
  | [] => 0
  | false::_ => 2
  | true::u => word m u

theorem good : Good 3 true (p m) := Stack.good 0 2 m true (by simp)

theorem stop_iff (u) : word m u = 2 ↔ p m u = 0 := by
  unfold word; split <;> simp [*]; split <;> decide

theorem padding (u d) (z : input m u = 2) : input m (u++[d]) = 2 := by
  rcases u with _|⟨_|_,u⟩
  · exact (by decide : (0 : Fin 3) ≠ 2) z |>.elim
  · rfl
  · exact (stop_iff m _).mpr ((good m).2.1 _ _ ((stop_iff m _).mp z))

theorem legal : aut.Legal (input m) (run (input m)) := by
  refine ⟨rfl,fun u => ?_⟩
  simp only [aut,decide_eq_true_eq,child_run,and_true]
  induction u using Labeling.snocInd with
  | nil => exact fun h => ((by decide : (0 : Fin 4) ≠ 3) h).elim
  | snoc u d _ =>
    rw [child_run,next]
    split
    next z => exact fun _ => padding m _ _ z
    intro eq; split at eq; contradiction; split at eq <;> contradiction

theorem shown (u) (h : p m u ≠ 0) : color (run (input m) (true::u)) = p m u := by
  induction u using Labeling.snocInd with
  | nil => simp [run,addressRun,input,next,color,p,paint,stack,push,List.replicate_succ]
  | snoc u d _ =>
    have nz : p m u ≠ 0 := fun z => h ((good m).2.1 u d z)
    change color (run (input m) ((true::u)++[d])) = _
    rw [child_run,input,next,ite_eq_right (mt (stop_iff m u).mp nz)]
    cases d
    · have le := left m u
      by_cases two : p m (u++[false]) = 2
      · simp [color,word,nz,two]
      · have one : p m (u++[false]) = 1 := by omega
        simp [color,word,nz,one]
    · rw [right m u h]; rfl

theorem accepts : aut.Accepting (input m) (run (input m)) := by
  refine ⟨legal m,fun δ => ?_⟩
  apply maxEven_succ.mp
  simp only [tail_pref]
  let d : Word.Ray := fun i => δ (i+1)
  have tail (b : Bool) (n) (z : ∀ i ≥ n, input m (b :: pref d i) = 2) :
      MaxEven (fun i => color (run (input m) (b :: pref d i))) := by
    refine steady (e := 2) (n := n+1) rfl ?_
    rintro (_|i) hi
    · omega
    · rw [pref_succ,← List.cons_append,child_run,z _ (by omega)]
      rfl
  cases h : δ 0
  · exact tail false 0 (fun _ _ => rfl)
  · by_cases live : ∀ i, p m (pref d i) ≠ 0
    · change MaxEven (fun i => color (run (input m) (true :: pref d i)))
      simp only [shown m _ (live _)]
      exact ((good m).2.2 d).1
    · simp only [Classical.not_forall,Classical.not_not,ne_eq] at live
      obtain ⟨n,h⟩ := live
      exact tail true n (fun i hi => (stop_iff m _).mpr (zeros (good m) d hi h))

theorem strict : ¬ HasIndex aut 0 2 := by
  apply direct _ 0 2 0 rfl
  · exact fun n => ⟨_,_,accepts n,shown n⟩
  · intro t r s a b u
    rw [deterministic a,deterministic b]

end Index.Domain.Challenge.Mixed
