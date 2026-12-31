import Cost.PrefixReturns
import Index.Sharp.RankFacts

namespace Cost.Prefix
open Index Index.Factor
open Index.Sharp

namespace Cascade

variable {X : Type} (A : Alg X)

abbrev size := A.elts.elems.length

theorem size_pos : 0 < size A := Nat.lt_of_lt_of_le (A.rank_pos A.one) (A.rank_le A.one)

def product (s : Nat → A.M) (u v : Nat) : A.M :=
  ((List.range' u (v-u)).map s).foldl A.mul A.one

theorem product_empty (s : Nat → A.M) (u : Nat) : product A s u u = A.one := by
  simp [product]

theorem product_one (s : Nat → A.M) (u : Nat) : product A s u (u+1) = s u := by
  simp [product,show u+1-u = 1 by omega,List.range'_succ,A.left]

theorem foldl_init (xs : List A.M) (a b : A.M) :
    xs.foldl A.mul (A.mul a b) = A.mul a (xs.foldl A.mul b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [A.assoc,ih]

theorem product_add (s : Nat → A.M) {u v w : Nat} (uv : u ≤ v) (vw : v ≤ w) :
    A.mul (product A s u v) (product A s v w) = product A s u w := by
  have eq := List.range'_append_1 (s := u) (m := v-u) (n := w-v)
  rw [show u+(v-u)=v by omega, show v-u+(w-v)=w-u by omega] at eq
  unfold product
  rw [← eq,List.map_append,List.foldl_append,← foldl_init,A.right]

theorem product_congr {s t : Nat → A.M} {u v : Nat} (eq : ∀ j, u ≤ j → j < v → s j = t j) :
    product A s u v = product A t u v := by
  unfold product
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp (show j ∈ List.range' u (v-u) 1 from hj)
  exact eq _ (by omega) (by omega)

def candidates (x : Nat → A.M) :=
  (List.range (size A+1)).filter (fun j => decide (0 < j ∧ j ≤ A.rank (x j)))

def choose (x : Nat → A.M) : Nat := (candidates A x).max?.getD 0

theorem choose_spec (x : Nat → A.M) :
    0 < choose A x ∧ choose A x ≤ size A ∧ choose A x ≤ A.rank (x (choose A x)) ∧
      ∀ j ≤ size A, 0 < j → j ≤ A.rank (x j) → j ≤ choose A x := by
  have mem : 1 ∈ candidates A x := by
    simp [candidates,size_pos A,show 1 ≤ A.rank (x 1) from A.rank_pos _]
  have present : (candidates A x).max? ≠ none := by
    intro eq
    have := List.max?_eq_none_iff.mp eq
    rw [this] at mem
    cases mem
  cases h : (candidates A x).max? with
  | none => exact (present h).elim
  | some j =>
    have spec := List.max?_eq_some_iff.mp h
    have valid := List.mem_filter.mp spec.1
    have jsize := List.mem_range.mp valid.1
    have polar := decide_eq_true_eq.mp valid.2
    have eq : choose A x = j := by simp [choose,h]
    refine ⟨eq.symm ▸ polar.1,by omega,by simpa only [eq] using polar.2,?_⟩
    intro k kb kp kr
    rw [eq]
    exact spec.2 k (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true_eq.mpr ⟨kp,kr⟩⟩)

def candidatesFrom (s : Nat → A.M) (n : Nat) (cut : Nat → Nat) (j : Nat) : A.M :=
  product A s (cut (j-1)) (n+1)

def cuts (s : Nat → A.M) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | n+1 => fun j => if choose A (candidatesFrom A s n (cuts s n)) ≤ j then n+1 else cuts s n j

def layer (s : Nat → A.M) (n : Nat) : Nat :=
  choose A (candidatesFrom A s n (cuts A s n))

def value (s : Nat → A.M) (n : Nat) : A.M :=
  candidatesFrom A s n (cuts A s n) (layer A s n)

theorem cuts_succ (s : Nat → A.M) (n j : Nat) :
    cuts A s (n+1) j = if layer A s n ≤ j then n+1 else cuts A s n j := rfl

theorem layer_pos (s : Nat → A.M) (n : Nat) : 0 < layer A s n := (choose_spec A _).1

theorem layer_le (s : Nat → A.M) (n : Nat) : layer A s n ≤ size A := (choose_spec A _).2.1

theorem value_rank (s : Nat → A.M) (n : Nat) : layer A s n ≤ A.rank (value A s n) :=
  (choose_spec A _).2.2.1

theorem rejected (s : Nat → A.M) (n : Nat) {j : Nat} (above : layer A s n < j) (fit : j ≤ size A) :
    A.rank (candidatesFrom A s n (cuts A s n) j) < j := by
  apply Nat.lt_of_not_ge
  intro ge
  have := (choose_spec A (candidatesFrom A s n (cuts A s n))).2.2.2 j fit (by omega) ge
  exact Nat.not_le_of_lt above this

theorem cuts_le (s : Nat → A.M) (n j : Nat) : cuts A s n j ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [cuts_succ]
    split <;> omega

theorem cuts_mono (s : Nat → A.M) {u v : Nat} (le : u ≤ v) (j : Nat) :
    cuts A s u j ≤ cuts A s v j := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step n le ih =>
    rw [cuts_succ]
    split
    · have := cuts_le A s n j
      omega
    · exact ih

theorem cuts_entry (s : Nat → A.M) (n : Nat) : cuts A s n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cuts_succ,ite_eq_right (Nat.not_le_of_lt (layer_pos A s n)),ih]

theorem cuts_exit (s : Nat → A.M) (n : Nat) : cuts A s n (size A) = n := by
  cases n
  · rfl
  · rw [cuts_succ,ite_eq_left (layer_le A s _)]

theorem cuts_sorted (s : Nat → A.M) (n : Nat) {i j : Nat} (le : i ≤ j) :
    cuts A s n i ≤ cuts A s n j := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [cuts_succ]
    by_cases h : layer A s n ≤ j
    · rw [ite_eq_left h]
      split
      · exact Nat.le_refl _
      · exact Nat.le.step (cuts_le A s n i)
    · rw [ite_eq_right h,ite_eq_right (fun k => h (Nat.le_trans k le))]
      exact ih

theorem lower_fixed (s : Nat → A.M) {u v j : Nat} (le : u ≤ v)
    (layers : ∀ k, u < k → k ≤ v → j < layer A s (k-1)) :
    cuts A s v j = cuts A s u j := by
  induction le with
  | refl => rfl
  | @step k le ih =>
    have gt : j < layer A s k := by simpa using layers (k+1) (Nat.lt_succ_of_le le) (Nat.le_refl _)
    rw [cuts_succ,ite_eq_right (Nat.not_le_of_lt gt)]
    exact ih (fun i a b => layers i a (Nat.le.step b))

def index (x : A.M) : Fin (size A) := by
  letI : DecidableEq A.M := A.eq
  exact ⟨A.elts.elems.idxOf x,List.idxOf_lt_length_iff.mpr (A.elts.covers x)⟩

theorem index_inj {x y : A.M} (eq : index A x = index A y) : x = y := by
  letI : DecidableEq A.M := A.eq
  have h := congrArg (fun (i : Fin (size A)) => A.elts.elems[i.val]) eq
  simpa only [index,List.getElem_idxOf] using h

/-- Order pairs by layer first and then the monoid enumeration. -/
def codePair (j : Fin (size A)) (x : A.M) : Fin (size A * size A) :=
  ⟨size A * j.val + (index A x).val,by
    have := (index A x).isLt
    have big := Nat.mul_le_mul_left (size A) (show j.val+1 ≤ size A from j.isLt)
    rw [Nat.mul_add,Nat.mul_one] at big
    omega⟩

def code (s : Nat → A.M) (n : Nat) : Fin (size A * size A) :=
  codePair A ⟨layer A s n - 1,by
    have := layer_pos A s n
    have := layer_le A s n
    omega⟩ (value A s n)

theorem code_div (s : Nat → A.M) (n : Nat) :
    (code A s n).val / size A = layer A s n - 1 := by
  simp [code, codePair, Nat.mul_add_div (size_pos A), Nat.div_eq_of_lt (index A (value A s n)).isLt]

theorem code_mod (s : Nat → A.M) (n : Nat) :
    (code A s n).val % size A = (index A (value A s n)).val := by
  simp [code,codePair,Nat.mod_eq_of_lt (index A (value A s n)).isLt]

theorem code_le_layer {s : Nat → A.M} {u v : Nat} (h : code A s u ≤ code A s v) :
    layer A s u ≤ layer A s v := by
  have div : (code A s u).val / size A ≤ (code A s v).val / size A := Nat.div_le_div_right (Fin.le_def.mp h)
  simp only [code_div] at div
  have := layer_pos A s u
  have := layer_pos A s v
  omega

theorem code_equal_value {s : Nat → A.M} {u v : Nat} (h : code A s u = code A s v) :
    value A s u = value A s v := by
  apply index_inj A
  apply Fin.ext
  have same := congrArg (fun (i : Fin (size A * size A)) => i.val % size A) h
  simpa only [code_mod] using same

/-- Report one color after each input edge. The root has no color. -/
def color (s : Nat → A.M) : Nat → Option (Fin (size A * size A))
  | 0 => none
  | n+1 => some (code A s n)

theorem color_pos {s : Nat → A.M} {n : Nat} (pos : 0 < n) :
    color A s n = some (code A s (n-1)) := by
  cases n with
  | zero => omega
  | succ _ => rfl

theorem color_layers {s : Nat → A.M} {u v : Nat} {c : Fin (size A * size A)}
    (group : Group (color A s) c u v) :
    0 < u ∧ 0 < v ∧ layer A s (u-1) = layer A s (v-1) ∧ value A s (u-1) = value A s (v-1) := by
  have up : 0 < u := by
    cases u
    · have h := group.1
      cases h
    · exact Nat.succ_pos _
  have vp : 0 < v := by
    cases v
    · have h := group.2.1
      cases h
    · exact Nat.succ_pos _
  have same : code A s (u-1) = code A s (v-1) := Option.some.inj
    ((color_pos A up).symm.trans (group.1.trans (group.2.1.symm.trans (color_pos A vp))))
  exact ⟨up,vp,Nat.le_antisymm
    (code_le_layer A (Fin.le_of_eq same)) (code_le_layer A (Fin.le_of_eq same.symm)),
    code_equal_value A same⟩

theorem group_layer_le {s : Nat → A.M} {u v : Nat} {c : Fin (size A * size A)}
    (group : Group (color A s) c u v) {k : Nat} (lo : u < k) (hi : k ≤ v) :
    layer A s (u-1) ≤ layer A s (k-1) := by
  obtain ⟨up,_,lv,_⟩ := color_layers A group
  by_cases eq : k = v
  · rw [eq,lv]
    exact Nat.le_refl _
  · have kp : 0 < k := by omega
    have base := Option.some.inj ((color_pos A up).symm.trans group.1)
    have col := group.2.2 k lo (by omega) _ (color_pos A kp)
    exact code_le_layer A (base.symm ▸ col)

theorem value_at_cut (s : Nat → A.M) {n : Nat} (pos : 0 < n) :
    value A s (n-1) = product A s (cuts A s n (layer A s (n-1)-1)) n := by
  cases n with
  | zero => omega
  | succ n =>
    change value A s n = product A s (cuts A s (n+1) (layer A s n-1)) (n+1)
    rw [cuts_succ,ite_eq_right (by have := layer_pos A s n; omega)]
    rfl

theorem at_stopping_layer (s : Nat → A.M) {n : Nat} (pos : 0 < n) :
    cuts A s n (layer A s (n-1)) = n := by
  cases n with
  | zero => omega
  | succ n =>
    change cuts A s (n+1) (layer A s n) = n+1
    rw [cuts_succ,ite_eq_left (Nat.le_refl _)]

/-- A nonempty string of returns to one color, without an intervening
smaller color, has the product of its first part. -/
theorem product_absorb {s : Nat → A.M} {u v w : Nat} {c : Fin (size A * size A)}
    (uv : u < v) (vw : v ≤ w) (gV : Group (color A s) c u v) (gW : Group (color A s) c u w) :
    product A s u w = product A s u v := by
  obtain ⟨up,vp,lv,pv⟩ := color_layers A gV
  obtain ⟨_,wp,lw,pw⟩ := color_layers A gW
  let j := layer A s (u-1)
  let p := value A s (u-1)
  let b := cuts A s u (j-1)
  have bu : b ≤ u := cuts_le A s u _
  have jpos : 0 < j := layer_pos A s _
  have bf (k) (uk : u ≤ k) (kw : k ≤ w) : cuts A s k (j-1) = b := by
    apply lower_fixed A s uk
    intro t lo hi
    have le := group_layer_le A gW lo (Nat.le_trans hi kw)
    change j ≤ layer A s (t-1) at le
    omega
  have wu : product A s b u = p := (value_at_cut A s up).symm
  have wv' : product A s b v = p := by
    have eq := value_at_cut A s vp
    rw [← pv,← lv,bf _ (Nat.le_of_lt uv) vw] at eq
    exact eq.symm
  have ww : product A s b w = p := by
    have eq := value_at_cut A s wp
    rw [← pw,← lw,bf _ (by omega) (Nat.le_refl _)] at eq
    exact eq.symm
  have hx : A.mul p (product A s u v) = p :=
    calc
      _ = A.mul (product A s b u) (product A s u v) := congrArg (fun q => A.mul q _) wu.symm
      _ = product A s b v := product_add A s bu (Nat.le_of_lt uv)
      _ = p := wv'
  have hy : A.mul p (product A s v w) = p :=
    calc
      _ = A.mul (product A s b v) (product A s v w) := congrArg (fun q => A.mul q _) wv'.symm
      _ = product A s b w := product_add A s (by omega) vw
      _ = p := ww
  have rankBound : A.rank (product A s u v) ≤ j := by
    by_cases top : j = size A
    · simpa only [top] using A.rank_le (product A s u v)
    · have fit : j+1 ≤ size A := by have := layer_le A s (u-1); change j ≤ size A at this; omega
      have advance : layer A s (v-1) < j+1 := by rw [← lv]; exact Nat.lt_succ_self _
      have ceiling := rejected A s (v-1) advance fit
      have stop : cuts A s u j = u := at_stopping_layer A s up
      let z := cuts A s (v-1) j
      have uz : u ≤ z := by
        have := cuts_mono A s (show u ≤ v-1 by omega) j
        rwa [stop] at this
      have zv : z ≤ v := Nat.le_trans (cuts_le A s _ _) (by omega)
      have bound : A.rank (product A s z v) ≤ j := by
        unfold candidatesFrom at ceiling
        rw [show v-1+1 = v by omega,Nat.add_sub_cancel] at ceiling
        exact Nat.le_of_lt_succ ceiling
      rw [← product_add A s uz zv]
      exact Nat.le_trans (A.rank_mul_right _ _) bound
  have rankEq : A.rank p = A.rank (product A s u v) := by
    have lower := value_rank A s (u-1)
    have upper := A.rank_mul_right p (product A s u v)
    rw [hx] at upper
    change j ≤ A.rank p at lower
    omega
  rw [← product_add A s (Nat.le_of_lt uv) vw,A.absorb rankEq hx hy]

theorem choose_congr {f g : Nat → A.M} (h : ∀ j, 0 < j → j ≤ size A → f j = g j) :
    choose A f = choose A g := by
  obtain ⟨fp,fb,fr,fm⟩ := choose_spec A f
  obtain ⟨gp,gb,gr,gm⟩ := choose_spec A g
  exact Nat.le_antisymm (gm _ fb fp (h _ fp fb ▸ fr)) (fm _ gb gp ((h _ gp gb).symm ▸ gr))

theorem cuts_congr {s t : Nat → A.M} {n : Nat} (h : ∀ i < n, s i = t i) :
    cuts A s n = cuts A t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have layerEq : layer A s n = layer A t n := by
      apply choose_congr
      intro j _ _
      unfold candidatesFrom
      rw [prev]
      exact product_congr A (fun i _ hi => h i hi)
    funext j
    rw [cuts_succ,cuts_succ,layerEq,prev]

theorem color_congr {s t : Nat → A.M} {n : Nat} (h : ∀ i < n, s i = t i) :
    color A s n = color A t n := by
  cases n with
  | zero => rfl
  | succ n =>
    have prev := cuts_congr A (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have prodEq (j) : candidatesFrom A s n (cuts A s n) j = candidatesFrom A t n (cuts A t n) j := by
      unfold candidatesFrom
      rw [prev]
      exact product_congr A (fun i _ hi => h i hi)
    have ley : layer A s n = layer A t n := choose_congr A (fun j _ _ => prodEq j)
    have vey : value A s n = value A t n := by
      unfold value
      rw [ley,prodEq]
    apply congrArg some
    apply Fin.ext
    simp only [code,codePair,ley,vey]

end Cascade
end Cost.Prefix
