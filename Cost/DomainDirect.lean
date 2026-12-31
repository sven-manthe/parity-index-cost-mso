import Cost.DomainForce
import Cost.DomainObserve

/-! A direct proof for the particular hierarchy witnesses in the
manuscript. The root is reserved for access. From its right child on
the nonzero stack levels must be visible as priorities, up to even
translation. At zero the continuation may use arbitrary colors. -/
namespace Index.Domain.Challenge
open Factor
open Factor.Odd (pref pref_succ)
open Cost.Prefix (maxEven_succ)
variable {l lo w m : Nat}

def right (δ : Word.Ray) : Word.Ray
  | 0 => true
  | i+1 => δ i

theorem right_pref (δ : Word.Ray) (i) :
    pref (right δ) (i+1) = true :: pref δ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pref_succ,ih,pref_succ δ]; rfl

theorem zeros {p : Paint} {b : Bool} {top : Nat} (good : Good top b p)
    (δ : Word.Ray) {i j : Nat} (le : i ≤ j) (z : p (pref δ i) = 0) : p (pref δ j) = 0 := by
  induction le with
  | refl => exact z
  | step _ ih => rw [pref_succ]; exact good.2.1 _ _ ih

private theorem peak_succ {f : Nat → Nat} {i j c}
    (h : Peak (fun n => f (n+1)) i j c) : Peak f (i+1) (j+1) c := by
  obtain ⟨⟨k,le,lt,e⟩,u⟩ := h
  refine ⟨⟨k+1,by omega,by omega,e⟩,?_⟩
  rintro (_|n) hi hj
  · omega
  · exact u n (by omega) (by omega)

theorem direct {A : Aut l} (uniq : UniqueColors A) (lo w z : Nat) (even : z % 2 = 0)
    (test : ∀ n, ∃ t r, A.Accepting t r ∧ ∀ u, Stack.paint lo w n u ≠ 0 →
      A.priority (r (true::u)) + z = Stack.paint lo w n u) :
    ¬ HasIndex A lo w := by
  rintro ⟨B,range,eq⟩
  let m := (Observe.product A B).states
  let p := Stack.paint lo w (m+1)
  have good : Good (lo+w+1) false p := Stack.good _ _ _ _ (by simp)
  obtain ⟨t,r,acc,e⟩ := test (m+1)
  obtain ⟨C⟩ := Observe.annotate A B range uniq (fun t => (eq t).mp) acc.1
    ((eq t).mpr ⟨r,acc⟩)
  let state : Addr → Fin (m+1) := fun u =>
    if p u = 0 then Fin.last m else (C.q (true::u)).castSucc
  refine no_answer lo w (m+1) ⟨⟨state,fun u _ => C.val (true::u),
    fun u _ => C.range _,?_,?_⟩⟩
  · intro δ
    have h := (maxEven_succ (f := fun i => C.val (pref (right δ) i))).mpr (C.fair _)
    simpa only [right_pref] using h
  · intro δ i j k c lt same odd par source target
    obtain ⟨⟨b,ib,bj,hit⟩,bound⟩ := source
    have start : p (pref δ i) ≠ 0 := by
      intro h
      have := (zeros good δ ib h).symm.trans hit
      omega
    have finish : p (pref δ j) ≠ 0 := by
      intro h
      simp only [state,ite_eq_right start,ite_eq_left h] at same
      exact Nat.ne_of_lt (C.q (true::pref δ i)).isLt (congrArg Fin.val same)
    have live (n) (hn : n < j) : p (pref δ n) ≠ 0 :=
      fun h => finish (zeros good _ (Nat.le_of_lt hn) h)
    simp only [state,ite_eq_right start,ite_eq_right finish,Fin.castSucc_inj] at same
    have atB := (e _ (live b bj)).trans hit
    apply C.noLoop (right δ) (i+1) (j+1) (k-z) c (by omega) (by omega)
      (by rwa [right_pref,right_pref]) (by omega) par
    · apply peak_succ
      simp only [right_pref]
      refine ⟨⟨b,ib,bj,by dsimp only; omega⟩,fun n le lt => ?_⟩
      have := (e _ (live n lt))
      have := bound n le lt
      dsimp only at *
      omega
    · apply peak_succ
      simpa only [right_pref] using target

end Index.Domain.Challenge
