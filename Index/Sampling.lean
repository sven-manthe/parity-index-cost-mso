import Index.Grid

/-! The two interval estimates in the sampling lemma of §3. -/
namespace Index.Round

/-- Counts since the latest higher priority. The action clears n positions
then adds inc at position n. It does not carry in this auxiliary list. -/
def tick : Nat → Nat → List Nat → List Nat
  | _, _, [] => []
  | 0, inc, d :: ds => (d + inc) :: ds
  | n+1, inc, _ :: ds => 0 :: tick n inc ds

def shift : List Nat → List Nat → List Nat
  | a :: xs, d :: ds => (a+d) :: shift xs ds
  | _, _ => []

def Within (h : Nat) (ds : List Nat) := ∀ d ∈ ds, d ≤ h

/-- An offset leaves h units of room above it. -/
def Room (K u h : Nat) (xs : List Nat) :=
  ∀ a ∈ xs, u ≤ a ∧ a + h + u < K

variable {K u v k h n inc x y z P Q l : Nat} {xs ds : List Nat}

theorem tick_length : (tick n inc ds).length = ds.length := by
  induction ds generalizing n with
  | nil => simp [tick]
  | cons d ds ih => cases n <;> simp [tick,ih]

theorem shift_length (hlen : xs.length = ds.length) : (shift xs ds).length = ds.length := by
  induction xs generalizing ds with
  | nil => cases ds <;> simp_all [shift]
  | cons a xs ih => cases ds <;> simp_all [shift]

theorem shift_zero : shift xs (List.replicate xs.length 0) = xs := by
  induction xs <;> simp_all [List.replicate_succ,shift]

theorem shift_band (hr : Room K u h xs) (hd : Within h ds) :
    Band K u (shift xs ds) := by
  induction xs generalizing ds with
  | nil => simp [shift,Band]
  | cons a xs ih =>
    cases ds with
    | nil => simp [shift,Band]
    | cons d ds =>
      simp only [shift,band_cons]
      have := hr a (by simp)
      have := hd d (by simp)
      exact ⟨by omega, ih (fun i hi => hr i (by simp [hi])) (fun i hi => hd i (by simp [hi]))⟩

theorem shift_max (hd : Within h ds) :
    ∀ i ∈ shift (List.replicate l u) ds, i ≤ u+h := by
  induction ds generalizing l with
  | nil => cases l <;> simp [List.replicate_succ,shift]
  | cons d ds ih =>
    cases l with
    | zero => simp [shift]
    | succ l =>
      simp only [List.replicate_succ, shift, List.forall_mem_cons]
      exact ⟨Nat.add_le_add_left (hd d (by simp)) _, ih (fun i hi => hd i (by simp [hi]))⟩

/-- This is where carries matter. The raw update can carry even though
the update of a comparison bound has the indicated digitwise estimate. -/
theorem update_bound (hlen : xs.length = ds.length)
    (hb : Band K u (shift xs ds)) (hn : n ≤ ds.length)
    (hi : n = ds.length → inc = 0) :
    update K n inc (pack K P (shift xs ds)) ≤ pack K P (shift xs (tick n inc ds)) := by
  induction ds generalizing xs n with
  | nil =>
    have : n = 0 := by simp_all
    subst n
    simp [hi rfl,tick,update]
  | cons d ds ih =>
    cases xs with
    | nil => simp at hlen
    | cons a xs =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      cases n with
      | zero => simp only [update,shift,tick,pack]; omega
      | succ n =>
        obtain ⟨ha,hb⟩ := band_cons.mp (show Band K u ((a+d) :: shift xs ds) from hb)
        have hrec := ih hlen hb (Nat.le_of_succ_le_succ hn)
          (fun he => hi (congrArg Nat.succ he))
        simp only [shift,tick,update,pack,pack_div (show a+d < K by omega)]
        exact Nat.le_trans (Nat.mul_le_mul_left K hrec) (Nat.le_add_left _ _)

/-- Finite segment starting at raw x with fresh counts. A route may be
the identity, in particular on the last incoming candidate before failure.
Every action affects only the low l digits. -/
inductive Segment (K u k l h x : Nat) : Nat → List Nat → Prop
  | start : Segment K u k l h x x (List.replicate l 0)
  | step {y z : Nat} {ds : List Nat} {n inc : Nat} :
      Segment K u k l h x y ds → n ≤ l → (n = l → inc = 0) → inc ≤ 1 →
      Within h (tick n inc ds) →
      Routes K u (k+l) (update K n inc y) z →
      Segment K u k l h x z (tick n inc ds)

theorem Segment.counts (r : Segment K u k l h x z ds) : ds.length = l ∧ Within h ds := by
  induction r with
  | start =>
    refine ⟨by simp, fun i hi => ?_⟩
    rw [(List.mem_replicate.mp hi).2]
    omega
  | step _ _ _ _ hw _ ih => exact ⟨tick_length.trans ih.1,hw⟩

theorem Segment.bound (r : Segment K u k l h x z ds)
    (hp : Grid K u k P) (hl : xs.length = l) (hr : Room K u h xs)
    (hx : x ≤ pack K P xs) : z ≤ pack K P (shift xs ds) := by
  induction r with
  | start => rwa [←hl, shift_zero]
  | @step y z ds n inc prev hn hi _ hw route ih =>
    obtain ⟨he,hd⟩ := prev.counts
    have hg := hp.join (shift_band hr hw)
      ((shift_length (hl.trans (tick_length.trans he).symm)).trans (tick_length.trans he))
    apply route _ hg
    exact Nat.le_trans (update_mono ih) (update_bound (hl.trans he.symm)
      (shift_band hr hd) (by omega) (by rw [he]; exact hi))

/-- The ceiling of an opening candidate immediately after clearing l digits. -/
theorem opening (hp : Ceiling K v k (drop K l x) P) (hv : v+v < K) :
    Ceiling K v (k+l) (update K l 0 x) (pack K P (List.replicate l v)) := by
  rw [update_clear]
  have hb := Band.replicate (n := l) (Nat.le_refl v) hv
  refine ⟨hp.1.join hb (by simp), ?_, ?_⟩
  · apply Nat.le_trans (pack_mono hp.2.1)
    have h0 := pack_min (P := P) (hb.weaken (Nat.zero_le v))
    simpa using h0
  · intro b hgrid hle
    obtain ⟨bs,hlen,hd,hq,hb'⟩ := hgrid.split
    have hh := drop_mono (K := K) (n := l) hle
    have hz := drop_pack (P := drop K l x)
      (Band.replicate (K := K) (n := l) (Nat.le_refl 0) (by omega))
    simp only [List.length_replicate] at hz
    rw [hz] at hh
    apply Nat.le_trans (pack_mono (hp.2.2 _ hq hh))
    have hmin := pack_min (P := drop K l b) hd
    rw [hlen, ← hb'] at hmin
    exact hmin

/-- The opening candidate can itself be rerouted at margin u. -/
theorem sample_first (hp : Ceiling K (u+h) k (drop K l x) P)
    (hv : u+h+(u+h) < K) (start : Routes K u (k+l) (update K l 0 x) y)
    (r : Segment K u k l h y z ds) :
    z ≤ pack K P (List.replicate l (u+h)) ∧
    ∃ B, Ceiling K (u+h) (k+l) z B ∧ B ≤ pack K P (List.replicate l (u+h)) := by
  have hr : Room K u h (List.replicate l u) := by
    intro i hi
    rw [(List.mem_replicate.mp hi).2]
    omega
  have hu := hp.1.weaken (Nat.le_add_right u h)
  have hy : y ≤ pack K P (List.replicate l u) := by
    apply start _ (hu.join (Band.replicate (Nat.le_refl u) (by omega)) (by simp))
    rw [update_clear]
    apply Nat.le_trans (pack_mono hp.2.1)
    have hm := pack_min (P := P) (Band.replicate (n := l) (K := K) (Nat.zero_le u) (by omega))
    simpa using hm
  have hz := r.bound hu (by simp) hr hy
  have hm := pack_max (K := K) (P := P) (shift_max (u := u) (l := l) r.counts.2)
  rw [shift_length (by simp [r.counts.1]), r.counts.1] at hm
  have le := Nat.le_trans hz hm
  obtain ⟨B,hB⟩ := ceiling_exists (opening hp hv).1 le
  exact ⟨le,B,hB,hB.2.2 _ (opening hp hv).1 le⟩

def NextLE (K v k l z Q : Nat) :=
  ∃ q, Ceiling K v k (drop K l z) q ∧ q ≤ Q

theorem next_bound (hq : Grid K v k Q) (hl : xs.length = l) (hb : Band K u xs)
    (hz : z ≤ pack K Q xs) : NextLE K v k l z Q := by
  have he := drop_mono (K := K) (n := l) hz
  rw [← hl, drop_pack hb, hl] at he
  obtain ⟨q,hq'⟩ := ceiling_exists hq he
  exact ⟨q,hq',hq'.2.2 _ hq he⟩

theorem no_failure (hp : Ceiling K (u+h) k (drop K l x) P)
    (hv : u+h+(u+h) < K) (start : Routes K u (k+l) (update K l 0 x) y)
    (r : Segment K u k l h y z ds) : NextLE K (u+h) k l z P :=
  next_bound hp.1 (by simp) (Band.replicate (Nat.le_refl _) hv)
    (sample_first hp hv start r).1

/-- After a routing, a fresh segment can start below any admissible tuple.
Only its prefix has to be rounded at the end of the segment. -/
theorem sample_second (hq : Grid K (u+h) k Q) (hl : xs.length = l)
    (hb : Band K (u+h) xs) (hy : y ≤ pack K Q xs)
    (r : Segment K u k l h y z ds) : NextLE K (u+h) k l z Q := by
  have hr : Room K u h xs := by
    intro i hi
    have := hb i hi
    omega
  have hz := r.bound (hq.weaken (Nat.le_add_right u h)) hl hr hy
  exact next_bound hq ((shift_length (hl.trans r.counts.1.symm)).trans r.counts.1)
    (shift_band hr r.counts.2) hz

/-- The ceiling of a strictly improved representative lies below the
minimum suffix at P. Thus the next sample strictly decreases, even if the
suffix grows outside the outer band. -/
theorem strict_drop {B : Nat}
    (hb : Ceiling K (u+h) (k+l) y B)
    (lt : B < pack K P (List.replicate l (u+h)))
    (r : Segment K u k l h y z ds) :
    ∃ q, Ceiling K (u+h) k (drop K l z) q ∧ q < P := by
  obtain ⟨bs,hl,hd,hq,he⟩ := hb.1.split
  have hlt : drop K l B < P := by
    apply Nat.lt_of_not_ge
    intro hn
    have hmin := pack_min (P := drop K l B) hd
    rw [hl, ← he] at hmin
    exact Nat.not_le_of_lt lt (Nat.le_trans (pack_mono (by omega)) hmin)
  obtain ⟨q,hq',hle⟩ := sample_second hq hl hd (Nat.le_trans hb.2.1 (Nat.le_of_eq he)) r
  exact ⟨q,hq',Nat.lt_of_le_of_lt hle hlt⟩
end Index.Round
