import Cost.BTree
import Cost.PrefixFixed

/-! Exact fixed-threshold regularity for B machines. Check the two
successors before truncating. The remembered priority is the one
on the incoming edge. -/
namespace Cost.BTree
open Index Index.Factor
open Cost.Prefix
variable {l : Nat} (B : BTree l) (b : Nat)

abbrev Watch := B.Q × (B.C → Fin (b+1)) × B.Priority

def delta (s : B.Watch b) (x : Fin l) (a : B.U) (d : Bool) :=
  Counter.act (B.ops x s.1 a d) (fun c => (s.2.1 c).val)

def step (s : B.Watch b) (x : Fin l) (a : B.U) (d : Bool) : B.Watch b :=
  (B.target x s.1 a d,
    (fun c => ⟨min (B.delta b s x a d c) b,Nat.lt_succ_of_le (Nat.min_le_right ..)⟩),
    B.color x s.1 a d)

def watch : Whole l :=
  letI : DecidableEq (B.C → Fin (b+1)) := Listing.decFunc (.fin _)
  { Q := B.Watch b
    U := B.U
    states := .prod (.fin _) (.prod (.arr _ (.fin _)) (.fin _))
    moves := .fin _
    eq := inferInstance
    eqU := inferInstance
    initial := fun s => B.initial s.1 && decide (∀ c, (s.2.1 c).val = 0)
    legal := fun s x a => B.enabled x s.1 a && decide (∀ d c, B.delta b s x a d c ≤ b)
    next := B.step b
    priority := fun s => s.2.2.val }

def capAut := (B.watch b).automaton

theorem capAut_iff (t : InputTree l) :
    (B.capAut b).accepts t ↔ B.low t b := by
  rw [capAut,Whole.automaton_iff]
  constructor
  · rintro ⟨s,a,init,legal,move,par⟩
    change Addr → B.Watch b at s
    change Addr → B.U at a
    have e (u d) : s (u++[d]) = B.step b (s u) (t u) (a u) d := move u d
    have h (u) : B.enabled (t u) (s u).1 (a u) = true ∧
        ∀ d c, B.delta b (s u) (t u) (a u) d c ≤ b :=
      ⟨(Bool.and_eq_true_iff.mp (legal u)).1,of_decide_eq_true (Bool.and_eq_true_iff.mp (legal u)).2⟩
    refine ⟨⟨fun u => (s u).1,a,fun u c => (s u).2.1 c,(Bool.and_eq_true_iff.mp init).1,
      funext (of_decide_eq_true (Bool.and_eq_true_iff.mp init).2),
      fun u => (h u).1,fun u d => congrArg Prod.fst (e u d),?_,
      fun u c => Nat.le_of_lt_succ ((s u).2.1 c).isLt,?_⟩⟩
    · intro u d
      funext c
      rw [e]
      exact Nat.min_eq_left ((h u).2 d c)
    · intro δ
      apply (Multi.shift (p := fun i => (s (Odd.pref δ i)).2.2.val) 1 ?_).mp (par δ)
      intro i
      rw [Nat.add_comm 1 i,Odd.pref_succ,e]
      rfl
  · rintro ⟨R⟩
    let col (u : Addr) (_ : B.Priority) (d : Bool) := B.color (t u) (R.q u) (R.a u) d
    let pr := addressRun (⟨0,by omega⟩ : B.Priority) col
    let s (u : Addr) : B.Watch b :=
      (R.q u,(fun c => ⟨R.count u c,Nat.lt_succ_of_le (R.cap u c)⟩),pr u)
    have bound (u d c) : B.delta b (s u) (t u) (R.a u) d c ≤ b := by
      have h := R.cap (u++[d]) c
      rw [R.update] at h
      exact h
    refine ⟨s,R.a,Bool.and_eq_true_iff.mpr ⟨R.init,decide_eq_true ?_⟩,
      fun u => Bool.and_eq_true_iff.mpr ⟨R.legal u,decide_eq_true (bound u)⟩,?_,?_⟩
    · intro c
      change R.count [] c = 0
      rw [R.zero]
    · intro u d
      refine Prod.ext (R.step u d) (Prod.ext (funext fun c => Fin.ext ?_) (addressRun_child ..))
      change R.count (u++[d]) c = min (B.delta b (s u) (t u) (R.a u) d c) b
      rw [R.update,Nat.min_eq_left (bound u d c)]
      rfl
    · intro δ
      apply (Multi.shift (p := fun i => (pr (Odd.pref δ i)).val) 1 ?_).mpr (R.parity δ)
      intro i
      rw [Nat.add_comm 1 i,Odd.pref_succ]
      exact congrArg Fin.val (addressRun_child _ col _ _)

end Cost.BTree
