import Cost.ProjectionGameTree

namespace Cost.Projection.Code
open Index Index.Factor
variable {w : Nat}

abbrev Decoration (w : Nat) := Fin w → Bool
abbrev Address := List Bool

/-- All bit addresses have suffixes of length w+1. The one-hot code is
read in reverse chronological order by the finite control. -/
def code (j : Fin w) (i : Fin (w+1)) : Bool := decide (i.val = j.val)

def suffix (j : Fin w) : Address := List.ofFn (fun i => code j i.rev)

@[simp] theorem suffix_length (j : Fin w) : (suffix j).length = w+1 := by simp [suffix]

private theorem ofFn_eq {n : Nat} {α : Type} {f g : Fin n → α} :
    List.ofFn f = List.ofFn g ↔ f = g := by
  constructor
  · intro eq
    funext j
    have h := congrArg (fun a : List α => a[j.val]?) eq
    simpa [List.getElem?_ofFn,j.isLt] using h
  · rintro rfl
    rfl

theorem suffix_injective {i j : Fin w} (h : suffix i = suffix j) : i = j := by
  have E := ofFn_eq.mp h
  let k : Fin (w+1) := ⟨i.val,by have := i.isLt; omega⟩
  have e := congrFun E k.rev
  simp only [Fin.rev_rev,code] at e
  have a : decide (k.val = i.val) = true := by simp [k]
  have b := of_decide_eq_true (e.symm.trans a)
  exact Fin.ext b

theorem address_injective {a b : Address} {i j : Fin w}
    (h : a ++ suffix i = b ++ suffix j) : a = b ∧ i = j := by
  have len := congrArg List.length h
  simp only [List.length_append,suffix_length] at len
  obtain ⟨eq,codeEq⟩ := List.append_inj h (by omega)
  exact ⟨eq,suffix_injective codeEq⟩

def decode (X : Address → Bool) (a : Address) : Decoration w :=
  fun j => X (a ++ suffix j)

noncomputable def encode (D : Address → Decoration w) (a : Address) : Bool := by
  classical
  exact if h : ∃ r j, a = r ++ suffix j then D h.choose h.choose_spec.choose else false

theorem decode_encode (D : Address → Decoration w) : decode (encode D) = D := by
  funext a j
  unfold decode encode
  have h : ∃ r i, a ++ suffix j = r ++ suffix i := ⟨a,j,rfl⟩
  rw [dite_eq_left h]
  obtain ⟨eq,bit⟩ := address_injective h.choose_spec.choose_spec
  exact (congrArg (fun r => D r h.choose_spec.choose) eq).symm.trans
    ((congrArg (D a) bit).symm)

def push {α : Type} (head : α) (old : Fin (w+1) → α) (i : Fin (w+1)) : α :=
  if i.val = 0 then head else old ⟨i.val-1,by have := i.isLt; omega⟩

def older {α : Type} (f : Nat → α) (default : α) (n : Nat) (i : Fin (w+1)) : α :=
  if i.val < n then f (n-(i.val+1)) else default

theorem older_step {α : Type} (f : Nat → α) (default : α) (n : Nat) :
    push (f n) (older (w := w) f default n) = older f default (n+1) := by
  funext i
  by_cases z : i.val = 0
  · simp [push,older,z]
  · have eq : (i.val-1 < n) = (i.val < n+1) := propext (by omega)
    simp [push,older,z,eq,show n-(i.val-1+1) = n+1-(i.val+1) by omega]

private theorem pref_ofFn {α : Type} (δ : Nat → α) (n : Nat) :
    Odd.pref δ n = List.ofFn (fun i : Fin n => δ i.val) := by
  apply List.ext_getElem (by simp [Odd.pref])
  intro i hi hj
  simp [Odd.pref]

/-- At the final cut the reversed direction register equals the
one-hot code exactly at the bit's assigned descendant. -/
theorem suffix_path (δ : Nat → Bool) (base : Nat) (j : Fin w) :
    Odd.pref δ (base+(w+1)) = Odd.pref δ base ++ suffix j ↔
      older δ false (base+(w+1)) = code j := by
  rw [Odd.pref_add,List.append_right_inj,pref_ofFn,suffix,ofFn_eq]
  have eval (i : Fin (w+1)) : older δ false (base+(w+1)) i.rev = δ (base+i.val) := by
    have v := i.isLt
    have rev := Fin.val_rev i
    unfold older
    rw [ite_eq_left (show i.rev.val < base+(w+1) by omega)]
    exact congrArg δ (by omega)
  constructor
  · intro eq
    funext i
    have h := congrFun eq i.rev
    simpa only [← eval i.rev,Fin.rev_rev] using h
  · intro eq
    funext i
    rw [← eval i,eq]

theorem address_ray (a : Address) : ∃ δ : Nat → Bool, Odd.pref δ a.length = a := by
  refine ⟨fun i => a[i]!,?_⟩
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [hj]

theorem pref_take (δ : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    (Odd.pref δ j).take i = Odd.pref δ i := by
  simp [Odd.pref,← List.map_take,List.take_range,Nat.min_eq_left h]

end Cost.Projection.Code
