import Index.Interval

/-! Raw updates and overflow, before introducing the selection procedure. -/
namespace Index.Round
variable {K u k l h x y i : Nat} {a : Action} {w : List Action} {xs : List Nat}

theorem pack_lt (hb : Band K u xs) : pack K 0 xs < K^xs.length := by
  induction xs with
  | nil => simp [pack]
  | cons d xs ih =>
    obtain ⟨hd,hb⟩ := band_cons.mp hb
    have hmm := Nat.mul_le_mul_left K (Nat.succ_le_of_lt (ih hb))
    rw [Nat.mul_succ] at hmm
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm,pack]
    omega

theorem Grid.lt (hg : Grid K u k x) : x < K^k := by
  obtain ⟨xs,rfl,hb,rfl⟩ := hg
  exact pack_lt hb

/-- This covers an incoming candidate too, by using identity as its route.
Thus the comparison rules out even a *first* flagged overflow. -/
theorem routed_finite (init : Routes K u (0+l) 0 x) (r : Inner K u 0 l x w y)
    (hs : Safe l h w) (hk : u+h+u < K) :
    ∃ B, Ceiling K u (0+l) y B := by
  have hr : Room K u h (List.replicate l u) := by
    intro i hi
    rw [(List.mem_replicate.mp hi).2]
    omega
  have hg : Grid K u 0 0 := ⟨[],rfl,by simp [Band],rfl⟩
  have hx := init _ (hg.join (Band.replicate (n := l) (Nat.le_refl u) (by omega)) (by simp)) (Nat.zero_le _)
  have hle := (r.segment hs).bound hg (by simp) hr hx
  exact ceiling_exists (hg.join (shift_band hr hs.within)
    ((shift_length (by simp [counts_length])).trans counts_length)) hle

theorem routed_safe (init : Routes K u (0+l) 0 x) (r : Inner K u 0 l x w y)
    (hs : Safe l h w) (hk : u+h+u < K) : y < K^l := by
  obtain ⟨_,hg,hb,_⟩ := routed_finite init r hs hk
  simpa using Nat.lt_of_le_of_lt hb hg.lt

def run (K x : Nat) (w : List Action) :=
  w.foldl (fun r a => update K a.n a.inc r) x

theorem run_append {v : List Action} : run K x (v ++ w) = run K (run K x v) w := by
  simp [run,List.foldl_append]

theorem drop_le : drop K i x ≤ x := by
  induction i generalizing x with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (Nat.div_le_self _ _)

/-- Within an interval without a higher priority, the prefix through i
never decreases and strictly increases on an occurrence of i. -/
theorem drop_update (hk : 0 < K) (hn : a.n ≤ i) :
    drop K i x + occ i a ≤ drop K i (update K a.n a.inc x) := by
  obtain ⟨n,b,hb⟩ := a
  change n ≤ i at hn
  change drop K i x + (if n = i then b else 0) ≤ drop K i (update K n b x)
  induction i generalizing n x with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [drop,update]
  | succ i ih =>
    cases n with
    | zero =>
      simp only [Nat.zero_ne_add_one, ite_false, Nat.add_zero, update]
      exact drop_mono (Nat.le_add_right _ _)
    | succ n =>
      simp only [drop,update,Nat.mul_div_cancel_left _ hk,Nat.succ.injEq]
      exact ih n (by omega)

theorem drop_run (hk : 0 < K) (hm : ∀ a ∈ w, a.n ≤ i) :
    drop K i x + (w.map (occ i)).sum ≤ drop K i (run K x w) := by
  induction w generalizing x with
  | nil => simp [run]
  | cons a w ih =>
    have ha := drop_update (x := x) hk (hm a (by simp))
    have ht := ih (x := update K a.n a.inc x) (fun b hb => hm b (by simp [hb]))
    rw [List.map_cons,List.sum_cons,←Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_right ha _) ht

/-- If every prefix from x avoids overflow, every interval meets the raw
emission cap. No routing is allowed in this direction. -/
theorem raw_safe (hk : 0 < K)
    (avoid : ∀ v r, w = v ++ r → run K x v < K^l) :
    Safe l (K^l - 1) w := by
  intro i hi left mid right he hm
  have he' := avoid _ _ he
  rw [run_append] at he'
  have ht := drop_run (x := run K x left) hk hm
  have hh : drop K i (run K (run K x left) mid) ≤ run K (run K x left) mid := drop_le
  omega
end Index.Round
