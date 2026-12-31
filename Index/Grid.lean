import Std

/-! Margins in base K. Suffixes are listed least significant digit first.
Numbers ≥ K^k all represent overflow at width k. -/
namespace Index.Round

def pack (K P : Nat) : List Nat → Nat
  | [] => P
  | a :: xs => a + K * pack K P xs

def drop (K : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => drop K n (x / K)

/-- Clear n bottom digits. Inc = 1 increments the next digit with carry.
Inc = 0 includes clearing with no increment, and n = inc = 0 is a blank. -/
def update (K : Nat) : Nat → Nat → Nat → Nat
  | 0, inc, x => x + inc
  | n+1, inc, x => K * update K n inc (x / K)

def Band (K u : Nat) (xs : List Nat) := ∀ a ∈ xs, u ≤ a ∧ a + u < K

def Grid (K u k b : Nat) :=
  ∃ xs, xs.length = k ∧ Band K u xs ∧ b = pack K 0 xs

/-- F_u(z) ≤ F_u(a), with both infinite included. -/
def Routes (K u k a z : Nat) :=
  ∀ b, Grid K u k b → a ≤ b → z ≤ b

/-- Finite ceiling. If no such b exists the ceiling is infinite. -/
def Ceiling (K u k a b : Nat) :=
  Grid K u k b ∧ a ≤ b ∧ Routes K u k a b

variable {K u v k a b c P Q n inc : Nat} {xs ys : List Nat}

theorem update_mono (hab : a ≤ b) : update K n inc a ≤ update K n inc b := by
  induction n generalizing a b with
  | zero => exact Nat.add_le_add_right hab _
  | succ n ih => exact Nat.mul_le_mul_left K (ih (Nat.div_le_div_right hab))

theorem update_clear : update K n 0 a = pack K (drop K n a) (List.replicate n 0) := by
  induction n generalizing a with
  | zero => simp [update, pack, drop]
  | succ n ih => simp [update, ih, drop, List.replicate_succ, pack]

theorem band_cons : Band K u (a :: xs) ↔ (u ≤ a ∧ a + u < K) ∧ Band K u xs := by
  simp [Band]

theorem Band.weaken (h : Band K v xs) (hu : u ≤ v) : Band K u xs := by
  intro i hi
  have := h i hi
  omega

theorem Band.replicate (h : u ≤ a) (ha : a + u < K) : Band K u (List.replicate n a) := by
  intro i hi
  have := (List.mem_replicate.mp hi).2
  subst i
  exact ⟨h, ha⟩

theorem pack_append : pack K P (xs ++ ys) = pack K (pack K P ys) xs := by
  induction xs <;> simp_all [pack]

theorem pack_div (ha : a < K) : (a + K * P) / K = P := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

theorem drop_pack (hx : Band K u xs) : drop K xs.length (pack K P xs) = P := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := band_cons.mp hx
    simp only [List.length_cons, pack, drop, pack_div (show a < K by omega), ih hx]

theorem drop_mono (h : a ≤ b) : drop K n a ≤ drop K n b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (Nat.div_le_div_right h)

theorem pack_mono (hp : P ≤ Q) : pack K P xs ≤ pack K Q xs := by
  induction xs with
  | nil => exact hp
  | cons a xs ih => exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) a

theorem pack_min (hx : Band K u xs) :
    pack K P (List.replicate xs.length u) ≤ pack K P xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    obtain ⟨ha,hx⟩ := band_cons.mp hx
    rw [List.length_cons, List.replicate_succ]
    exact Nat.add_le_add ha.1 (Nat.mul_le_mul_left _ (ih hx))

theorem pack_max (hx : ∀ i ∈ xs, i ≤ v) :
    pack K P xs ≤ pack K P (List.replicate xs.length v) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [List.length_cons, List.replicate_succ]
    exact Nat.add_le_add (hx a (by simp))
      (Nat.mul_le_mul_left _ (ih (fun i hi => hx i (by simp [hi]))))

theorem Grid.weaken (h : Grid K v k b) (hu : u ≤ v) : Grid K u k b := by
  obtain ⟨xs,he,hx,rfl⟩ := h
  exact ⟨xs,he,hx.weaken hu,rfl⟩

theorem Grid.join (hp : Grid K u k P) (hx : Band K u xs) (hn : xs.length = n) :
    Grid K u (k+n) (pack K P xs) := by
  obtain ⟨ys,he,hy,rfl⟩ := hp
  refine ⟨xs ++ ys, by simp [he, hn, Nat.add_comm], ?_, pack_append.symm⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hx i) (hy i)

theorem Grid.split (h : Grid K u (k+n) b) :
    ∃ xs, xs.length = n ∧ Band K u xs ∧ Grid K u k (drop K n b) ∧
      b = pack K (drop K n b) xs := by
  obtain ⟨ds,he,hd,rfl⟩ := h
  have hl : (ds.take n).length = n := by simp [he, Nat.min_eq_left (show n ≤ k+n by omega)]
  have ht : Band K u (ds.take n) := fun i hi => hd i (List.mem_of_mem_take hi)
  have hr : Band K u (ds.drop n) := fun i hi => hd i (List.mem_of_mem_drop hi)
  have hpack : pack K 0 ds = pack K (pack K 0 (ds.drop n)) (ds.take n) := by
    rw [← pack_append, List.take_append_drop]
  have hdrop := drop_pack (P := pack K 0 (ds.drop n)) ht
  rw [hl, ← hpack] at hdrop
  exact ⟨_,hl,ht,⟨_,by simp [he],hr,hdrop⟩,by rw [hdrop,hpack]⟩

theorem Routes.relax (h : Routes K u k a b) (hu : u ≤ v) : Routes K v k a b :=
  fun _ hb => h _ (hb.weaken hu)

theorem ceiling_exists (hb : Grid K u k b) (ha : a ≤ b) :
    ∃ c, Ceiling K u k a c := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : Routes K u k a b
    · exact ⟨b,hb,ha,h⟩
    · simp [Routes] at h
      obtain ⟨d,hd,had,hdb⟩ := h
      exact ih d hdb hd had

theorem routes_iff (hc : Ceiling K u k a b) : Routes K u k a c ↔ c ≤ b :=
  ⟨fun h => h b hc.1 hc.2.1, fun h d hd had => Nat.le_trans h (hc.2.2 d hd had)⟩

theorem nested (h : Ceiling K u k a b) (hu : u ≤ v) :
    Ceiling K v k b c ↔ Ceiling K v k a c := by
  constructor
  · rintro ⟨hc,hbc,hr⟩
    exact ⟨hc,Nat.le_trans h.2.1 hbc,fun d hd had => hr d hd (h.2.2.relax hu d hd had)⟩
  · rintro ⟨hc,hac,hr⟩
    exact ⟨hc,h.2.2.relax hu c hc hac,fun d hd hbd => hr d hd (Nat.le_trans h.2.1 hbd)⟩
end Index.Round
