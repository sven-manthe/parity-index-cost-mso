import Index.Limit.FromEve
import Index.Limit.Graph

/-! Arrange b counters in b slots. The first non-hold action of
the active test either advances its digit or clears it and moves
its counter to the back. Both cases erase the less significant
digits. An inactive counter counts as a clear on every step. -/
namespace Index.Limit.Digits
open Round
variable {b k : Nat}

abbrev Store (b k : Nat) := (Fin b → Fin b) × (Fin b → Fin (k+1))
abbrev Actions (b : Nat) := Fin b → BOp

def zero (b k : Nat) : Store b k := (id,fun _ => ⟨0,by omega⟩)

def candidates (x : Store b k) (u : Actions b) :=
  b :: ((List.finRange b).filter (fun c => u c != .hold)).map (fun c => (x.1 c).val)

def first (x : Store b k) (u : Actions b) := (candidates x u).min (by simp [candidates])

def rise (x : Store b k) (u : Actions b) : Bool :=
  decide (∃ c, (x.1 c).val = first x u ∧ u c = .incrementCheck ∧ (x.2 (x.1 c)).val < k)

def signal (x : Store b k) (u : Actions b) (c : Fin b) : Bool :=
  decide ((x.1 c).val = first x u) && !rise x u

def rotate (j : Nat) (i : Fin b) : Fin b :=
  if i.val < j then i else if i.val = j then ⟨b-1,by have := i.isLt; omega⟩ else ⟨i.val-1,by omega⟩

def digit (j : Nat) (up : Bool) (x : Store b k) (i : Fin b) : Fin (k+1) :=
  if i.val < j then x.2 i
  else if h : i.val = j ∧ up = true ∧ (x.2 i).val < k then ⟨(x.2 i).val+1,by omega⟩
  else ⟨0,by omega⟩

def next (x : Store b k) (u : Actions b) : Store b k :=
  (fun c => if rise x u then x.1 c else rotate (first x u) (x.1 c),
   digit (first x u) (rise x u) x)

variable (x : Store b k) (u : Actions b)

theorem inj (h : Function.Injective x.1) : Function.Injective (next x u).1 := by
  intro i j e
  apply h
  apply Fin.ext
  simp only [next,rotate] at e
  split at e
  · exact congrArg Fin.val e
  repeat' split at e
  all_goals have a := congrArg Fin.val e; (try simp only at a); omega

theorem first_le (c) (a : u c ≠ .hold) : first x u ≤ (x.1 c).val := by
  apply List.min_le_of_mem
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,by simp [a],rfl⟩)


theorem rises (h : Function.Injective x.1) (c) (e : (x.1 c).val = first x u) :
    rise x u = true ↔ u c = .incrementCheck ∧ (x.2 (x.1 c)).val < k := by
  rw [rise,decide_eq_true_eq]
  constructor
  · rintro ⟨d,a,p⟩
    have := h (Fin.ext (a.trans e.symm))
    exact this ▸ p
  · exact fun p => ⟨c,e,p⟩

theorem graph : Graph.Step x.2 (next x u).2 := by
  by_cases e : first x u < b
  · refine .inr ⟨⟨_,e⟩,?_,?_,?_⟩
    · intro i h
      simp [next,digit,show i.val < first x u from h]
    · simp only [next,digit]
      split
      · omega
      split <;> simp
    · intro i h
      change first x u < i.val at h
      simp [next,digit,show ¬i.val < first x u by omega,show i.val ≠ first x u by omega]
  left
  funext i
  simp [next,digit,show i.val < first x u by omega]

def value (x : Store b k) (c : Fin b) := (x.2 (x.1 c)).val

theorem erases (c) (e : first x u ≤ (x.1 c).val)
    (reset : (x.1 c).val = first x u → rise x u = false) :
    value (next x u) c = 0 := by
  have ge : first x u ≤ ((next x u).1 c).val := by
    simp only [next,rotate]
    repeat' split
    all_goals (try simp only); omega
  have off : ((next x u).1 c).val = first x u → rise x u ≠ true := by
    intro eq up
    simp only [next,up,ite_true] at eq
    exact Bool.noConfusion (up.symm.trans (reset eq))
  change (digit _ _ x ((next x u).1 c)).val = 0
  unfold digit
  split
  · omega
  split
  · rename_i h
    exact False.elim (off h.1 h.2.1)
  rfl

theorem held (h : Function.Injective x.1) (c) (e : u c = .hold) :
    value (next x u) c ≤ value x c := by
  by_cases a : (x.1 c).val < first x u
  · have eq : (next x u).1 c = x.1 c := by simp [next,rotate,a]
    unfold value
    rw [eq]
    simp [next,digit,a]
  rw [erases x u c (Nat.le_of_not_gt a) (fun eq =>
    Bool.eq_false_iff.mpr fun p => by
      have := ((rises x u h c eq).mp p).1; simp [e] at this)]
  exact Nat.zero_le _

theorem grow (h : Function.Injective x.1) (c) (e : u c = .incrementCheck) :
    value (next x u) c ≤ value x c + 1 ∧
      (signal x u c = true → k ≤ value x c) := by
  have a := first_le x u c (by simp [e])
  by_cases eq : (x.1 c).val = first x u
  · have r := rises x u h c eq
    by_cases small : value x c < k
    · have up := r.mpr ⟨e,small⟩
      simp [signal,up,value,next,digit,eq]
      split <;> simp
    rw [erases x u c a (fun _ => Bool.eq_false_iff.mpr (fun p => small (r.mp p).2))]
    exact ⟨Nat.zero_le _,fun _ => Nat.le_of_not_gt small⟩
  rw [erases x u c a (fun p => (eq p).elim)]
  simp [signal,eq]

theorem clear (h : Function.Injective x.1) (c) (e : u c = .clear) :
    value (next x u) c = 0 := by
  apply erases x u c (first_le x u c (by simp [e]))
  intro eq
  simp [Bool.eq_false_iff,rises x u h c eq,e]


theorem safe (h : Function.Injective x.1) (c) (op : SOp) (on : Bool)
    (act : u c = activeOp op on) (n : Nat) (low : value x c ≤ n)
    (high : on = false → k < n) :
    value (next x u) c ≤ Sharp.advance op n ∧
      (track op on (signal x u c) = false → k < Sharp.advance op n) := by
  cases on with
  | false =>
    rw [clear x u h c (by simpa [activeOp] using act)]
    have := high rfl
    cases op <;> simp [track,Sharp.advance] <;> omega
  | true =>
    cases op with
    | clear | checkReset =>
      rw [clear x u h c (by simpa [activeOp] using act)]
      simp [track,Sharp.advance]
    | hold => exact ⟨Nat.le_trans (held x u h c act) low,by simp [track]⟩
    | increment =>
      have g := grow x u h c act
      simp only [Sharp.advance,track,Bool.true_and,Bool.not_eq_false']
      exact ⟨by omega,fun l => Nat.lt_succ_of_le (Nat.le_trans (g.2 l) low)⟩

theorem stays (h : Function.Injective x.1) (c) (e : u c ≠ .clear)
    (live : u c = .incrementCheck → signal x u c ≠ true) :
    ((next x u).1 c).val ≤ (x.1 c).val ∧
      (first x u ≤ (x.1 c).val → ((next x u).1 c).val = (x.1 c).val → rise x u = true) := by
  by_cases up : rise x u = true
  · simp [next,up]
  have neq : (x.1 c).val ≠ first x u := by
    intro eq
    have m : (x.1 c).val ∈ candidates x u := eq.symm ▸
      (show first x u ∈ candidates x u from List.min_mem _)
    rcases List.mem_cons.mp m with large|m
    · omega
    obtain ⟨d,a,l⟩ := List.mem_map.mp m
    have diff : u d ≠ .hold := by simpa using a
    have eqd : d = c := by exact h (Fin.ext l)
    subst d
    apply live (by cases f : u c <;> simp_all)
    simp [signal,up,eq]
  simp [next,up,rotate,neq]
  split <;> simp <;> omega


theorem advance (i : Fin b) (hi : i.val ≤ first x u)
    (up : i.val = first x u → rise x u = true) :
    (x.2 i).val ≤ ((next x u).2 i).val ∧
      (i.val = first x u → (x.2 i).val < ((next x u).2 i).val) := by
  rcases Nat.eq_or_lt_of_le hi with eq|lt
  · have a := up eq
    obtain ⟨c,r,_,small⟩ := of_decide_eq_true a
    have same : x.1 c = i := Fin.ext (r.trans eq.symm)
    rw [same] at small
    simp [next,digit,eq,a,small]
  simp [next,digit,lt,Nat.ne_of_lt lt]

variable (z : Nat → Store b k) (v : Nat → Actions b)
    (step : ∀ i, z (i+1) = next (z i) (v i))
include step

/-- After all selected slots below j have stopped clearing or
wrapping, eventually no slot below j is selected. -/
theorem beyond (j : Nat) (bd : j ≤ b) (N : Nat)
    (inc : ∀ i ≥ N, first (z i) (v i) < j → rise (z i) (v i) = true) :
    ∃ n ≥ N, ∀ i ≥ n, j ≤ first (z i) (v i) := by
  induction j with
  | zero => exact ⟨N,Nat.le_refl _,fun _ _ => Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨m,ge,le⟩ := ih (by omega) (fun i a l => inc i a (by omega))
    let c : Fin b := ⟨j,bd⟩
    let r (i : Nat) := k - ((z i).2 c).val
    have a (i) (hi : m ≤ i) :
        r (i+1) ≤ r i ∧ (j = first (z i) (v i) → r (i+1) < r i) := by
      have ha := advance (z i) (v i) c (le i hi) (fun h => inc i (by omega)
        (Nat.lt_succ_of_le (Nat.le_of_eq h.symm)))
      unfold r
      rw [step]
      refine ⟨by omega,fun e => ?_⟩
      have := ha.2 e
      omega
    obtain ⟨n,mn,endAt⟩ := Selection.rank_tail Nat.lt_wfRel.wf r m
      (fun i hi => Nat.eq_or_lt_of_le (a i hi).1)
    refine ⟨n,by omega,fun i hi => ?_⟩
    have neq := mt (a i (by omega)).2 (endAt i hi).2
    have := le i (by omega)
    omega

theorem quiet (init : z 0 = zero b k) (c : Fin b)
    (live : ∀ i, v i c = .incrementCheck → signal (z i) (v i) c = true →
      v (i+1) c = .clear) : Quiet (fun i => v i c) := by
  have perm (i) : Function.Injective (z i).1 := by
    induction i with
    | zero => rw [init]; exact fun _ _ e => e
    | succ i ih => rw [step]; exact inj _ _ ih
  apply Classical.or_iff_not_imp_left.mpr
  intro absent loud
  obtain ⟨N,noclear⟩ := not_often absent
  let r (i) := ((z i).1 c).val
  have move (i) (hi : N ≤ i) :
      r (i+1) ≤ r i ∧ (first (z i) (v i) ≤ r i → r (i+1) = r i → rise (z i) (v i) = true) := by
    unfold r
    rw [step]
    exact stays _ _ (perm i) c (noclear i hi)
      (fun e a => noclear _ (by omega) (live i e a))
  obtain ⟨m,ge,stable⟩ := Selection.rank_tail Nat.lt_wfRel.wf r N
    (fun i hi => Nat.eq_or_lt_of_le (move i hi).1)
  have bd : r m + 1 ≤ b := ((z m).1 c).isLt
  obtain ⟨n,mn,never⟩ := beyond z v step _ bd m (by
    intro i hi le
    apply (move i (by omega)).2
    · rw [(stable i hi).1]; omega
    · rw [(stable i hi).1,(stable (i+1) (by omega)).1])
  obtain ⟨i,hi,e⟩ := loud n
  change v i c = .incrementCheck at e
  have f : first (z i) (v i) ≤ r i := first_le _ _ c (by rw [e]; decide)
  rw [(stable i (by omega)).1] at f
  exact Nat.not_lt_of_le f (never i hi)

end Index.Limit.Digits
