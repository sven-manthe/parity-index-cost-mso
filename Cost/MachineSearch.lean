import Cost.MachineSim

/-! The search predicate at stage t checks all s ≤ t for acceptance
within t steps. Both bounds go to infinity together. -/
namespace Cost.Machine.Sim
open Pilot

def index (p : List Pilot.Op) (m y : Nat) := pair (pair m (program p)) y

def tryOne (x j t s : Nat) : Bool :=
  let m := head (head x)
  let prog := tail (head x)
  yes prog (iterate (tick m prog) (beginCode m (tail x) j s) t)

def found (x j t : Nat) : Bool :=
  decide (total (fun s => (tryOne x j t s).toNat) (t+1) ≠ 0)

theorem found_iff (x j t : Nat) :
    found x j t = true ↔ ∃ s < t+1, tryOne x j t s = true := by
  simp [found,total_zero]

theorem tryOne_iff (p : List Pilot.Op) (m : Nat) (hm : 3 < m) (y j t s : Nat) :
    tryOne (index p m y) j t s = true ↔
      let c := iterate (advance p) (beginAt m y j s) t
      step p c = none ∧ c.2 ⟨3,hm⟩ 0 = true := by
  simp only [tryOne,index,head_pair,tail_pair]
  exact yes_iff (iterate_correct (begin_correct m y j s) p t) p hm

theorem search_iff (p : List Pilot.Op) (m : Nat) (hm : 3 < m) (y j : Nat) :
    (∃ t, found (index p m y) j t = true) ↔ ∃ s, Accept p m hm y j s := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨s,_,ok⟩ := (found_iff ..).mp h
    exact ⟨s,_,iterate_reaches p _ t,(tryOne_iff p m hm ..).mp ok⟩
  · rintro ⟨s,c,run,stop,ok⟩
    obtain ⟨n,h⟩ := reaches_iterate run stop
    refine ⟨max s n,(found_iff ..).mpr ⟨s,by omega,(tryOne_iff p m hm ..).mpr ?_⟩⟩
    simp only [h _ (Nat.le_max_right ..)]
    exact ⟨stop,ok⟩

end Cost.Machine.Sim
