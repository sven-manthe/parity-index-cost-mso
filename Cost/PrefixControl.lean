import Cost.PrefixProfile

namespace Cost.Prefix.Cascade
open Index Index.Sharp

variable {X : Type} (A : Alg X)

abbrev Registers := Fin (size A) → A.M

def initial : Registers A := fun _ => A.one

def readReg (q : Registers A) (j : Nat) : A.M :=
  if h : j < size A then q ⟨j,h⟩ else A.one

/-- The suffix of all pending products that would be flushed into
layer j, with the new token at the end. -/
def regSuffix (q : Registers A) (x : A.M) (j : Nat) :=
  A.mul (product A (readReg A q) (j-1) (size A)) x

def regStep (q : Registers A) (x : A.M) : Registers A × Fin (size A * size A) :=
  let j := choose A (regSuffix A q x)
  let p := regSuffix A q x j
  let next (i : Fin (size A)) := if i.val+1 < j then q i else if i.val+1 = j then p else A.one
  (next,codePair A ⟨j-1,by
    have := (choose_spec A (regSuffix A q x)).1
    have := (choose_spec A (regSuffix A q x)).2.1
    omega⟩ p)

def blocks (s : Nat → A.M) (n : Nat) : Registers A :=
  fun i => product A s (cuts A s n i.val) (cuts A s n (i.val+1))

theorem blocks_initial (s : Nat → A.M) : blocks A s 0 = initial A := by
  funext i
  exact product_empty A s 0

/-- The block products concatenate to the corresponding interval
in the original stream. -/
theorem blocks_fold (s : Nat → A.M) (n : Nat) {i j : Nat} (ij : i ≤ j) (jm : j ≤ size A) :
    product A (readReg A (blocks A s n)) i j = product A s (cuts A s n i) (cuts A s n j) := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    rw [product_empty, product_empty]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      rw [product_empty, product_empty]
    · have h : i ≤ j := by omega
      rw [← product_add A _ h (show j ≤ j+1 from Nat.le_succ j),product_one, ih h (by omega)]
      rw [readReg,dite_eq_left (show j < size A by omega)]
      change A.mul (product A s (cuts A s n i) (cuts A s n j))
        (product A s (cuts A s n j) (cuts A s n (j+1))) = _
      exact product_add A s (cuts_sorted A s n h) (cuts_sorted A s n (Nat.le_succ j))

theorem suffix_correct (s : Nat → A.M) (n j : Nat) (fit : j ≤ size A) :
    regSuffix A (blocks A s n) (s n) j = candidatesFrom A s n (cuts A s n) j := by
  rw [regSuffix,blocks_fold A s n (show j-1 ≤ size A by omega) (Nat.le_refl _),cuts_exit,
    ← product_one A s n,product_add A s (cuts_le A s n _) (show n ≤ n+1 from Nat.le_succ n)]
  rfl

theorem regStep_correct (s : Nat → A.M) (n : Nat) :
    regStep A (blocks A s n) (s n) = (blocks A s (n+1),code A s n) := by
  have layerEq : choose A (regSuffix A (blocks A s n) (s n)) = layer A s n :=
    choose_congr A (fun j _ fit => suffix_correct A s n j fit)
  have valueEq : regSuffix A (blocks A s n) (s n) (choose A (regSuffix A (blocks A s n) (s n))) =
      value A s n := by
    rw [layerEq,suffix_correct A s n _ (layer_le A s n)]
    rfl
  apply Prod.ext
  · funext i
    change (if i.val+1 < _ then blocks A s n i else if i.val+1 = _ then _ else A.one) = _
    rw [layerEq,suffix_correct A s n _ (layer_le A s n)]
    by_cases low : i.val+1 < layer A s n
    · simp [blocks,low,cuts_succ,show ¬ layer A s n ≤ i.val by omega,
        Nat.not_le_of_lt low]
    · by_cases eq : i.val+1 = layer A s n
      · simp only [ite_eq_right low,ite_eq_left eq]
        change value A s n = product A s (cuts A s (n+1) i.val) (cuts A s (n+1) (i.val+1))
        rw [cuts_succ A s n i.val,ite_eq_right (by omega),cuts_succ A s n (i.val+1),ite_eq_left (by omega)]
        unfold value candidatesFrom
        rw [← eq,Nat.add_sub_cancel]
      · simp [blocks,low,eq,cuts_succ,show layer A s n ≤ i.val by omega,
          show layer A s n ≤ i.val+1 by omega,product_empty]
  · change codePair A ⟨_,_⟩ _ = code A s n
    unfold code
    congr 1
    exact Fin.ext (congrArg (fun j => j-1) layerEq)

/-- One finite register per layer is enough to implement the
deterministic color computation. -/
def scan (s : Nat → A.M) : Nat → Registers A
  | 0 => initial A
  | n+1 => (regStep A (scan s n) (s n)).1

theorem scan_correct (s : Nat → A.M) (n : Nat) :
    scan A s n = blocks A s n := by
  induction n with
  | zero => exact (blocks_initial A s).symm
  | succ n ih =>
    simp [scan,ih,regStep_correct]

theorem scan_color (s : Nat → A.M) (n : Nat) :
    (regStep A (scan A s n) (s n)).2 = code A s n := by
  simp [scan_correct,regStep_correct]

def registerListing : Listing (Registers A) := .arr (size A) A.elts

end Cost.Prefix.Cascade
