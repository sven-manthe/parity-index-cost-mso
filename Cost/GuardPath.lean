import Cost.MachineRoutes
import Index.OddSplice

/-! A path test for the nonlocal part of the binary input guard.
A ray eventually stays in padding or it decomposes into whole
rounds. The converse must also cover starts away from the root. -/
namespace Cost.Projection.Guard
open Index.Round Index.Factor
open Cost.Machine.Shape Cost.Row Cost.Row.Binary

variable {α : Type}

def barred : Symbol α → Bool
  | .row true | .pad => true
  | _ => false

def unitYes : Symbol α → Bool
  | .mark true true false => true
  | _ => false

def Clean (t : Full α) (δ : Nat → Bool) :=
  Often (fun i => barred (t (Odd.pref δ i)) = true) ∧
  Eventually (fun i => unitYes (t (Odd.pref δ i)) = false)

def On (δ : Nat → Bool) (u : Address) := Odd.pref δ u.length = u

variable {u v : Address} {δ : Nat → Bool}

theorem take_pref {i j : Nat} (h : i ≤ j) :
    (Odd.pref δ j).take i = Odd.pref δ i := by
  simp [Odd.pref,← List.map_take,List.take_range,Nat.min_eq_left h]

theorem On.cut (h : On δ (u ++ v)) : On δ u := by
  have e := take_pref (δ := δ) (show u.length ≤ (u++v).length by simp)
  rw [h] at e
  simpa [On] using e.symm

theorem On.here (δ : Nat → Bool) (i : Nat) : On δ (Odd.pref δ i) := by simp [On]

theorem nested (u : Nat → Address) (more : ∀ i, ∃ d v, u (i+1) = u i ++ d :: v) :
    ∃ δ, ∀ i, On δ (u i) := by
  have len (i) : i ≤ (u i).length := by
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨d,v,e⟩ := more i
      rw [e,List.length_append,List.length_cons]
      omega
  have get {i j k} (h : i ≤ j) (hk : k < (u i).length) : (u j)[k]? = (u i)[k]? := by
    induction h with
    | refl => rfl
    | @step j h ih =>
      obtain ⟨d,v,e⟩ := more j
      have some : (u j)[k]? ≠ none := by rw [ih,List.getElem?_eq_getElem hk]; simp
      have lt : k < (u j).length := Nat.lt_of_not_ge (fun ge => some (List.getElem?_eq_none ge))
      rw [e,List.getElem?_append_left lt,ih]
  let δ := fun k => (u (k+1))[k]?.getD false
  refine ⟨δ,fun i => ?_⟩
  apply List.ext_getElem (by simp)
  intro k hk lt
  have eq : (u (k+1))[k]? = (u i)[k]? := by
    rcases Nat.le_total i (k+1) with h|h
    · exact get h lt
    · exact (get h (len (k+1))).symm
  simp [δ,eq,lt]

theorem markLen (u : Address) (e : Mark) : (markAt u e).length = u.length+e.slot+3 := by
  simp [markAt,slotAt,along]; omega

variable {t : Full α} {U : Nat → Address} {E : Nat → Mark}

theorem growth (R : Route t U E) (i) :
    (U (i+1)).length = (U i).length + (E i).slot + 4 := by
  rw [R.path,List.length_append,markLen]; rfl

theorem long (R : Route t U E) (i) : i ≤ (U i).length := by
  induction i with
  | zero => omega
  | succ i ih => rw [growth R]; omega

theorem through (R : Route t U E) : ∃ δ, ∀ i, On δ (U i) := by
  apply nested
  intro i
  rw [R.path,markAt,slotAt,along,List.replicate_succ]
  simp only [List.append_assoc,List.cons_append]
  exact ⟨_,_,rfl⟩

theorem cover (R : Route t U E) {m n : Nat} (le : (U m).length ≤ n) :
    ∃ i ≥ m, (U i).length ≤ n ∧ n < (U (i+1)).length := by
  obtain ⟨i,ok,last⟩ := greatest_nat
    (p := fun i => m ≤ i ∧ (U i).length ≤ n) ⟨m,Nat.le_refl _,le⟩
    (b := n) (fun i hi => Nat.le_trans (long R i) hi.2)
  exact ⟨i,ok.1,ok.2,Nat.lt_of_not_ge fun h => by have := last (i+1) ⟨by omega,h⟩; omega⟩

theorem segment (R : Route t U E) (onR : ∀ i, On δ (U i)) {n i}
    (lo : (U i).length ≤ n) (hi : n < (U (i+1)).length) :
    Odd.pref δ n = U i ∨ (∃ h ≤ (E i).slot, Odd.pref δ n = along (U i) h) ∨
      Odd.pref δ n = slotAt (U i) (E i).slot ∨ Odd.pref δ n = markAt (U i) (E i) := by
  have endp := onR (i+1)
  rw [R.path] at endp
  have mk := endp.cut
  have sl := mk.cut
  have atCell := sl.cut
  rw [growth R] at hi
  by_cases last : n = (markAt (U i) (E i)).length
  · exact .inr (.inr (.inr (last.symm ▸ mk : Odd.pref δ n = _)))
  by_cases slot : n = (slotAt (U i) (E i).slot).length
  · subst n; exact .inr (.inr (.inl sl))
  by_cases root : n = (U i).length
  · subst n; exact .inl (onR i)
  rw [markLen] at last
  simp only [slotAt,along,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at slot
  let h := n - (U i).length - 1
  have small : h ≤ (E i).slot := by unfold h; omega
  have ext : along (U i) (E i).slot = along (U i) h ++ List.replicate ((E i).slot-h) false := by
    simp only [along,List.append_assoc,List.replicate_append_replicate]
    rw [show h+1+((E i).slot-h) = (E i).slot+1 by omega]
  change On δ (along (U i) (E i).slot) at atCell
  rw [ext] at atCell
  refine .inr (.inl ⟨h,small,?_⟩)
  rw [show n = (along (U i) h).length by simp [along,h]; omega]
  exact atCell.cut

end Cost.Projection.Guard
