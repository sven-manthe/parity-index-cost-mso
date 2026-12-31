import Cost.Limited
import Cost.Routing
import Index.Optimized

namespace Cost.Prefix
open Index Index.Factor
variable {l : Nat}

def universalS (S : STree l) :=
  Limit.trees.adapt.test S (guard (everyTree l))

theorem universalS_iff (S : STree l) :
    universalS S = true ↔ ∃ b, ∀ t, ¬ S.high t b := by
  rw [universalS,guard_test]
  exact exists_congr fun _ =>
    ⟨fun h t => h t (everyTree_iff _),fun h t _ => h t⟩

def universalB (B : BTree l) := universalS B.convert

theorem universalB_iff (B : BTree l) :
    universalB B = true ↔ ∃ b, ∀ t, B.low t b := by
  obtain ⟨_,_,u,d⟩ := B.polynomial
  rw [universalB,universalS_iff]
  exact ⟨fun ⟨k,h⟩ => ⟨_,fun t => d k t (h t)⟩,fun ⟨b,h⟩ => ⟨_,fun t => u b t (h t)⟩⟩

def Stabilizes (L : InputTree l → Nat → Prop) :=
  ∃ b, ∀ k ≥ b, ∀ t, L t k ↔ L t b

theorem limited_iff_stabilizes {L : InputTree l → Nat → Prop}
    (mono : ∀ t i j, i ≤ j → L t i → L t j) : Limited L ↔ Stabilizes L := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨b,fun k le t => ⟨fun a => h _ ⟨k,a⟩,mono t b k le⟩⟩
  · rintro ⟨b,h⟩
    exact ⟨b,fun t ⟨k,a⟩ => (h (max b k) (Nat.le_max_left ..) t).mp
      (mono t _ _ (Nat.le_max_right ..) a)⟩

theorem stabilizesB (B : BTree l) : limitedB B = true ↔ Stabilizes B.low := by
  rw [limitedB_iff]
  apply limited_iff_stabilizes
  rintro t i j le ⟨R⟩
  exact ⟨⟨R.q,R.a,R.count,R.init,R.zero,R.legal,R.step,R.update,
    fun u c => Nat.le_trans (R.cap u c) le,R.parity⟩⟩

theorem stabilizesS (S : STree l) : limitedS S = true ↔ Stabilizes (fun t b => ¬ S.high t b) := by
  rw [limitedS_iff]
  apply limited_iff_stabilizes
  rintro t i j le low ⟨ρ,high⟩
  apply low
  refine ⟨ρ,fun δ => ?_⟩
  obtain ⟨leg,par,cnt⟩ := high δ
  exact ⟨leg,par,fun c k h => Nat.lt_of_le_of_lt le (cnt c k h)⟩

end Cost.Prefix

namespace Cost.Routing
open Index.Factor.Optimized

/-- Appendix C. One state, two source priorities and target [1,2].
The second estimate reduces memory while increasing the correction. -/
theorem one_state_example (h : Nat) :
    let H := max 1 h
    let n := 1 * 4^1 * Counter.factorial 1
    let K := 2 * margin n 1 H + H + 2
    let t := evens 1 1
    4^1 * Counter.factorial 1 * (1 + slots n t) = 64 ∧
    Counter.series K 1 - 1 = 17 * H + 1 ∧
    labels 1 2 t + 1 = 22 ∧
    correction (states 1 2 t) 1 h = 26 * H + 6 := by
  intro H n K t
  refine ⟨by rw [show t = 1 by rfl,single]; rfl,?_,rfl,?_⟩
  · change Counter.series (2 * (8 * H) + H + 2) 1 - 1 = _
    simp only [Counter.series,Nat.zero_add,Nat.pow_one]
    omega
  · change max H (2 * (13 * H + 2)^1 + 2) = _
    rw [Nat.pow_one]
    omega

end Cost.Routing
