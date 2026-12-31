import Index.CostMachines
import Index.Path

/-! Independent B counters. The order is oldest reset first.
The least significant digit has index zero. -/
namespace Cost.Counter
open Index Index.Round
open Index.Factor.Greedy (Op)

abbrev Ops (C : Type) := C → BOp
abbrev Values (C : Type) := C → Nat
variable {C : Type}

def act (op : Ops C) (x : Values C) : Values C := fun i => (op i).apply (x i)
def stays (op : Ops C) (i : C) : Bool := decide (op i ≠ .clear)
def keep (op : Ops C) (l : List C) := l.filter (stays op)
def rear (op : Ops C) (l : List C) := l.filter (fun i => !(stays op i))
def shuffle (op : Ops C) (l : List C) := keep op l ++ rear op l

def emit (op : Ops C) : List C → Action
  | [] => ⟨0,0,by decide⟩
  | i::l => match op i with
    | .hold => emit op l
    | .incrementCheck => ⟨l.length,1,by decide⟩
    | .clear => ⟨l.length+1,0,by decide⟩

theorem perm (op : Ops C) (l : List C) : (shuffle op l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons i l ih =>
    unfold shuffle keep rear at *
    by_cases ok : stays op i = true
    · simpa [List.filter_cons,ok] using ih.cons i
    · simp [ok]
      exact List.perm_middle.trans (ih.cons i)

theorem fits (op : Ops C) (l : List C) : Fits l.length (emit op l) := by
  induction l with
  | nil => simp [emit,Fits]
  | cons i l ih =>
    cases h : op i <;> simp [emit,h,Fits] at * <;> omega

variable {op : Ops C} {a b : List C} {i : C}

/-- Before a nonresetting occupant the only possible change is
deletion of earlier identities. -/
theorem move (ok : op i ≠ .clear) (a b : List C) :
    ∃ c, shuffle op (a ++ i::b) = keep op a ++ i::c ∧
      (keep op a).length + c.length = a.length + b.length := by
  let c := keep op b ++ rear op (a ++ i::b)
  have eq : shuffle op (a ++ i::b) = keep op a ++ i::c := by
    simp [shuffle,keep,stays,ok,c]
  have len := (perm op (a ++ i::b)).length_eq
  rw [eq] at len
  simp only [List.length_append,List.length_cons] at len
  exact ⟨c,eq,by omega⟩

theorem kept (bound : (emit op (a ++ i::b)).n ≤ b.length) :
    keep op a = a ∧ op i ≠ .clear ∧
    ∀ x : Nat, x + occ b.length (emit op (a ++ i::b)) ≤ (op i).apply x := by
  induction a with
  | nil =>
    cases h : op i with
    | hold =>
      have fit := (fits op b).2
      simp only [List.nil_append,emit,h] at bound ⊢
      refine ⟨rfl,by decide,fun x => ?_⟩
      unfold occ
      split
      · rw [fit (by assumption)]; exact Nat.le_refl _
      · exact Nat.le_refl _
    | clear => simp [emit,h] at bound; omega
    | incrementCheck => simp [keep,emit,h,occ,Op.apply]
  | cons j a ih =>
    cases h : op j with
    | hold =>
      simp only [List.cons_append,emit,h] at bound ⊢
      obtain ⟨k,ok,eq⟩ := ih bound
      exact ⟨by simp [keep,stays,h] at k ⊢; exact k,ok,eq⟩
    | clear | incrementCheck => simp [emit,h] at bound <;> omega


theorem ordered (unchanged : keep op a = a) (ok : op i ≠ .clear) (b : List C) :
    let e := emit op (a ++ i::b)
    (e.n ≤ b.length ∧ op i = .hold) ∨ (b.length ≤ e.n ∧ e.inc = 1) := by
  induction a with
  | nil =>
    cases h : op i with
    | hold => exact .inl ⟨by simpa [emit,h] using (fits op b).1,rfl⟩
    | clear => contradiction
    | incrementCheck => simp [emit,h]
  | cons j a ih =>
    have all := List.filter_eq_self.mp unchanged
    have self : keep op a = a :=
      List.filter_eq_self.mpr fun k hk => all k (List.mem_cons_of_mem _ hk)
    have good := all j List.mem_cons_self
    cases h : op j with
    | hold => simpa only [List.cons_append,emit,h] using ih self
    | clear => simp [stays,h] at good
    | incrementCheck => simp [emit,h]; omega

variable {K d x n m : Nat}

theorem update_strict (pos : 0 < K) (n x : Nat) : x < update K n 1 x := by
  induction n generalizing x with
  | zero => simp [update]
  | succ n ih =>
    rw [update]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_left K (ih (x/K)))
    rw [Nat.mul_succ]
    have := Nat.mod_add_div x K
    have := Nat.mod_lt x pos
    omega

theorem prefix_strict (pos : 0 < K) (le : m ≤ n) :
    drop K m x < drop K m (update K n 1 x) := by
  induction m generalizing n x with
  | zero => exact update_strict pos n x
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [drop,update,drop,Nat.mul_div_cancel_left _ pos]
      exact ih (by omega)

theorem prefix_lt (n m : Nat) (lt : x < K^(n+m)) : drop K m x < K^n := by
  induction m generalizing x with
  | zero => exact lt
  | succ m ih =>
    rw [drop]
    apply ih
    rw [← Nat.add_assoc, Nat.pow_succ,Nat.mul_comm] at lt
    exact Nat.div_lt_of_lt_mul lt

def series (K : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => series K n + K^(n+1)

theorem series_mono (K : Nat) (h : m ≤ n) : series K m ≤ series K n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [series]; omega

theorem series_last {K : Nat} (h : 0 < n) : K^n ≤ series K n := by
  cases n with
  | zero => omega
  | succ => rw [series]; omega

/-- An earlier reset releases one entire base-K prefix worth of
credit, covering the old prefix and a possible simultaneous increment. -/
def Credit (K d : Nat) (l : List C) (v : Values C) (raw : Nat) :=
  ∀ i, ∃ a b, l = a ++ i::b ∧
    v i + series K (a.length+1) ≤ series K d + drop K b.length raw

variable {l : List C} {v : Values C}

theorem Credit.initial (all : ∀ i, i ∈ l) (len : l.length = d) : Credit K d l (fun _ => 0) 0 := by
  intro i
  obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp (all i)
  rw [eq,List.length_append,List.length_cons] at len
  have := series_mono K (show a.length+1 ≤ d by omega)
  exact ⟨a,b,eq,by dsimp; omega⟩

theorem Credit.lt (h : Credit K d l v x) (len : l.length = d) (lt : x < K^d)
    (i : C) : v i < series K d := by
  obtain ⟨a,b,eq,credit⟩ := h i
  rw [eq,List.length_append,List.length_cons] at len
  have := prefix_lt (x := x) (K := K) (a.length+1) b.length (by rwa [show a.length+1+b.length = d by omega])
  have := series_last (K := K) (show 0 < a.length+1 by omega)
  omega


def advance (K x : Nat) (e : Action) := update K e.n e.inc x

theorem Credit.step (h : Credit K d l v x) (len : l.length = d)
    (lt : x < K^d) (pos : 0 < K) (op : Ops C) :
    Credit K d (shuffle op l) (act op v) (advance K x (emit op l)) := by
  intro i
  obtain ⟨a,b,rfl,credit⟩ := h i
  have full := (perm op (a ++ i::b)).length_eq.trans len
  rw [List.length_append,List.length_cons] at len
  by_cases reset : op i = .clear
  · have mem := (perm op (a ++ i::b)).mem_iff.mpr (show i ∈ a ++ i::b by simp)
    obtain ⟨r,s,eq⟩ := List.mem_iff_append.mp mem
    rw [eq,List.length_append,List.length_cons] at full
    have := series_mono K (show r.length+1 ≤ d by omega)
    exact ⟨r,s,eq,by rw [act,reset,Op.apply]; omega⟩
  obtain ⟨c,eq,width⟩ := move reset a b
  refine ⟨_,_,eq,?_⟩
  have smaller : (keep op a).length ≤ a.length := List.length_filter_le _ _
  rcases Nat.eq_or_lt_of_le smaller with same|short
  · have self : keep op a = a := List.filter_eq_self.mpr
      (List.length_filter_eq_length_iff.mp same)
    rw [same,show c.length = b.length by omega,act]
    rcases ordered self reset b with ⟨le,hold⟩|⟨ge,inc⟩
    · have cmp := drop_update (x := x) pos le
      rw [hold,Op.apply,advance]
      omega
    · have cmp := prefix_strict (x := x) pos ge
      have max : (op i).apply (v i) ≤ v i + 1 := by cases op i <;> simp [Op.apply]
      rw [advance,inc]
      omega
  · have prefixBound := prefix_lt (x := x) (K := K) (a.length+1) b.length
      (by rwa [show a.length+1+b.length = d by omega])
    have saved := series_mono K (show (keep op a).length+1 ≤ a.length from short)
    rw [series] at credit
    have max : act op v i ≤ v i + 1 := by unfold act; cases op i <;> simp [Op.apply]
    omega

end Cost.Counter
