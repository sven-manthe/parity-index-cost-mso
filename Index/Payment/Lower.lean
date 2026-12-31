import Index.Payment.Rounds
import Index.Payment.Lists

namespace Index.Payment

variable {N K : Nat} {Mem : Type} {S : Controller N Mem}

noncomputable def Lane.advanceIf (d : Nat) (yes mark : Bool) (x : Lane S K) : Lane S K :=
  open Classical in
  if h : Legal S x.config d yes ∧ BeforeSink K x.config.1 d yes
  then x.advance d yes mark h.1 h.2 else x

theorem Lane.advanceIf_eq {d yes mark} {x : Lane S K}
    (legal : Legal S x.config d yes) (live : BeforeSink K x.config.1 d yes) :
    x.advanceIf d yes mark = x.advance d yes mark legal live := by
  simp [Lane.advanceIf, legal, live]

def laneRank (wf : WellFounded (Marked S K)) (x : Lane S K) : Rank wf :=
  rank wf x.live

theorem Lane.advance_order {d yes mark} {x : Lane S K}
    (legal : Legal S x.config d yes) (live : BeforeSink K x.config.1 d yes)
    (wf : WellFounded (Marked S K)) :
    let y := x.advance d yes mark legal live
    (mark = true → Rank.lt wf (laneRank wf y) (laneRank wf x)) ∧
      rankLE wf y.live x.live := by
  intro y
  have e : Edge S K mark y.live x.live := .round legal live rfl
  constructor
  · intro hm
    subst mark
    exact rankLT_of_step wf (.cons e (.empty _))
  · apply rankLE_of_descendants wf
    intro c p
    have := path_prepend S e p
    simpa [Marked] using this

structure Bundle (wf : WellFounded (Marked S K)) where
  word : Public
  lanes : List (Lane S K)
  nonempty : lanes ≠ []
  synchronized : ∀ x ∈ lanes, x.config.1 = word
  sorted : lanes.Pairwise (fun a b => Rank.lt wf (laneRank wf b) (laneRank wf a))
  credit : ∀ j, j ≤ lanes.length → tally j word ≤ ((lanes.take j).map Lane.charge).sum

theorem lanes_bound (wf : WellFounded (Marked S K))
    (encode : Mem → Fin N) (injective : Function.Injective encode) {w : Public}
    {xs : List (Lane S K)} (sync : ∀ x ∈ xs, x.config.1 = w)
    (sorted : xs.Pairwise (fun a b => Rank.lt wf (laneRank wf b) (laneRank wf a))) :
    xs.length ≤ N := by
  let mem := fun x : Lane S K => encode x.config.2
  have hn : (xs.map mem).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have hs := (List.pairwise_iff_getElem.mp sorted) i j hi hj hij
    have heq : xs[i].live = xs[j].live := Subtype.ext (Prod.ext
      ((sync _ (List.getElem_mem hi)).trans (sync _ (List.getElem_mem hj)).symm) (injective he))
    change rankLT wf xs[j].live xs[i].live at hs
    rw [heq] at hs
    exact rankLT_irrefl wf _ hs
  have hc := hn.length_le_of_subset (l₂ := List.finRange N) (fun x _ => List.mem_finRange x)
  simpa using hc

theorem rank_trans (wf : WellFounded (Marked S K)) {a b c : Rank wf}
    (h : Rank.lt wf a b) (g : Rank.lt wf b c) : Rank.lt wf a c := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  induction c using Quotient.inductionOn
  exact rankLT_trans wf (fun p q => marked_trans S p q) h g

theorem charge_step {xs : List (Lane S K)} {w : Public}
    (credit : ∀ j, j ≤ xs.length → tally j w ≤ ((xs.take j).map Lane.charge).sum) :
    let d := xs.length
    let yes := xs.any (Lane.pay d)
    ∀ j, j ≤ d →
      tally j ((d, yes) :: w) ≤
        ((xs.take j).map fun x => x.charge + bit (x.pay d)).sum := by
  intro d yes j hj
  rw [sum_charge_add]
  have hcr := credit j hj
  have hdj : ¬ d < j := by omega
  by_cases h : d = j ∧ yes = true
  · have hjd : j = xs.length := h.1.symm
    have hp : ∃ x ∈ xs.take j, 0 < bit (x.pay d) := by
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h.2
      refine ⟨x, ?_, by simp [bit, hp]⟩
      simpa [hjd] using hx
    have hs := sum_charge_positive hp
    simp only [tally, ite_eq_right hdj, ite_eq_left h]
    omega
  · simp only [tally, ite_eq_right hdj, ite_eq_right h]
    omega


def Bundle.measure {wf : WellFounded (Marked S K)} (b : Bundle wf) : Tuple (Rank wf) N :=
  padded N (fun i => (b.lanes.map (laneRank wf))[i]?)

theorem extend_bundle (wf : WellFounded (Marked S K)) (peak : Peak S K)
    (encode : Mem → Fin N) (injective : Function.Injective encode)
    (b : Bundle wf) :
    ∃ b' : Bundle wf,
      (Tuple.order (Rank.lt_wf wf) N).rel b'.measure b.measure := by
  let d := b.lanes.length
  let yes := b.lanes.any (Lane.pay d)
  let w' := (d, yes) :: b.word
  have hd : 0 < d := List.length_pos_iff.mpr b.nonempty
  have hN : d ≤ N := lanes_bound wf encode injective b.synchronized b.sorted
  have legal : ∀ x ∈ b.lanes, Legal S x.config d yes := by
    intro x hx
    exact ⟨hd, hN, fun hp => List.any_eq_true.mpr ⟨x, hx, hp⟩⟩
  have credit : ∀ j, j ≤ d → tally j w' ≤
      ((b.lanes.take j).map fun x => x.charge + bit (x.pay d)).sum :=
    charge_step b.credit
  have cap := sum_charge_bound (fun x : Lane S K => x.charge + bit (x.pay d))
    b.lanes K (fun x hx => peak x.config x.charge x.reaches d yes (legal x hx))
  have noStop : BeforeSink K b.word d yes := by
    have hc := credit d (Nat.le_refl d)
    have ht : b.lanes.take d = b.lanes := List.take_of_length_le (Nat.le_refl d)
    rw [ht] at hc
    exact Nat.le_trans hc cap
  have live : ∀ x ∈ b.lanes, BeforeSink K x.config.1 d yes := by
    intro x hx
    rwa [b.synchronized x hx]
  let f := Lane.advanceIf (S := S) (K := K) d yes false
  let xlast := b.lanes.getLast b.nonempty
  have hxlast : xlast ∈ b.lanes := List.getLast_mem b.nonempty
  let z := xlast.advance d yes true (legal _ hxlast) (live _ hxlast)
  have f_eq : ∀ x (hx : x ∈ b.lanes),
      f x = x.advance d yes false (legal x hx) (live x hx) :=
    fun x hx => Lane.advanceIf_eq (legal x hx) (live x hx)
  have down : ∀ x ∈ b.lanes,
      laneRank wf (f x) = laneRank wf x ∨ Rank.lt wf (laneRank wf (f x)) (laneRank wf x) := by
    intro x hx
    rw [f_eq x hx]
    have hle := (Lane.advance_order (legal x hx) (live x hx) wf (mark := false)).2
    rcases rankLE_or_rankLT wf x.live (x.advance d yes false (legal x hx) (live x hx)).live
      with hup | hlt
    · exact Or.inl (Quotient.sound ⟨hle, hup⟩)
    · exact Or.inr hlt
  have last : ∀ x ∈ b.lanes, Rank.lt wf (laneRank wf z) (laneRank wf x) := by
    have hlt : Rank.lt wf (laneRank wf z) (laneRank wf xlast) :=
      (Lane.advance_order (legal _ hxlast) (live _ hxlast) wf (mark := true)).1 rfl
    have happ : b.lanes.dropLast ++ [xlast] = b.lanes :=
      List.dropLast_concat_getLast b.nonempty
    have hs := List.pairwise_append.mp (happ.symm ▸ b.sorted)
    intro x hx
    rw [← happ] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact rank_trans wf hlt (hs.2.2 x hx xlast (by simp))
    · have he : x = xlast := by simpa using hx
      rwa [he]
  obtain ⟨ys, hys, hsort, samePrefix, elems, i, hi, heq, hlt⟩ :=
    select_prefix (lt := Rank.lt wf) (fun h g => rank_trans wf h g) (laneRank wf) b.lanes f z b.sorted down last
  have sync : ∀ y ∈ ys, y.config.1 = w' := by
    intro y hy
    rcases elems y hy with hm | rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      rw [f_eq x hx]
      change (d, yes) :: x.config.1 = w'
      rw [b.synchronized x hx]
    · change (d, yes) :: xlast.config.1 = w'
      rw [b.synchronized xlast hxlast]
  have nextCredit : ∀ j, j ≤ ys.length →
      tally j w' ≤ ((ys.take j).map Lane.charge).sum := by
    intro j hj
    by_cases h : j ≤ d
    · rw [samePrefix j hj h, ← List.map_take, List.map_map]
      have hsum : ((b.lanes.take j).map (Lane.charge ∘ f)).sum =
          ((b.lanes.take j).map fun x => x.charge + bit (x.pay d)).sum := by
        congr 1
        apply List.map_congr_left
        intro x hx
        change (f x).charge = x.charge + bit (x.pay d)
        rw [f_eq x (List.mem_of_mem_take hx)]
        rfl
      rw [hsum]
      exact credit j h
    · simp [w', tally, show d < j by omega]
  let b' : Bundle wf := ⟨w', ys, hys, sync, hsort, nextCredit⟩
  have hiN : i < N := Nat.lt_of_lt_of_le hi (lanes_bound wf encode injective sync hsort)
  exact ⟨b', padded_lt (Rank.lt_wf wf) hiN heq hlt⟩

/-- No controller with N private states wins at peak K in the round arena.
The co-Büchi condition uses the equivalent marked-block presentation of
a play with infinitely many marks. -/
theorem no_winning_controller (S : Controller N Mem) (K : Nat)
    (encode : Mem → Fin N) (injective : Function.Injective encode) (peak : Peak S K) : InfinitelyMarked S K := by
  classical
  apply Classical.byContradiction
  intro finiteMarks
  let wf := marked_wf S finiteMarks
  let root : Lane S K := ⟨([], S.initial), 0, .root⟩
  let b : Bundle wf :=
    ⟨[], [root], by simp, by simp [root], by simp, by simp [tally]⟩
  have tupleWF := (Tuple.order (Rank.lt_wf wf) N).wf
  have impossible (m : Tuple (Rank wf) N) (b : Bundle wf)
      (hm : b.measure = m) : False := by
    induction m using tupleWF.induction generalizing b with
    | h m ih =>
      obtain ⟨b', hb'⟩ := extend_bundle wf peak encode injective b
      exact ih b'.measure (hm ▸ hb') b' rfl
  exact impossible b.measure b rfl

end Index.Payment
