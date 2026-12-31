import Index.Limit.Threshold

/-! A single finite winning controller gives one common B cap.
For each S threshold we choose a particular deactivation schedule. -/
namespace Index.Limit.Task
open Factor

variable {F : Task} {x : F.V} (H : F.arena.Eve (F.beginAt x))

namespace Build

abbrev Cell := H.S × (Fin F.ns → Nat)

def root : Cell H := (H.start,fun _ => 0)

def branch (k : Nat) (q : Cell H) (d : Bool) : F.Response :=
  (d,fun c => decide (k ≤ q.2 c))

def cmd (q : Cell H) (d : Bool) (c : Fin F.ns) :=
  F.sop (H.pos q.1).1 (H.play q.1) d c

def next (k : Nat) (q : Cell H) (d : Bool) : Cell H :=
  (H.update q.1 (branch H k q d),fun c => Sharp.advance (cmd H q d c) (q.2 c))

def atNode (k : Nat) (a : Addr) := a.foldl (next H k) (root H)

theorem at_child (k : Nat) (a : Addr) (d : Bool) :
    atNode H k (a++[d]) = next H k (atNode H k a) d := by
  simp [atNode]

theorem uniform (s : Nat → H.S) (d : Nat → F.Response)
    (start : s 0 = H.start) (step : ∀ i, s (i+1) = H.update (s i) (d i))
    (c : Fin F.nb) (n : Nat) :
    bCount (fun i => F.bop (H.pos (s i)).1 (H.play (s i)) (d i).1 c) n ≤ H.states.elems.length := by
  refine pump_bound H.states (fun a z b => b = H.update a z)
    (fun a z => F.bop (H.pos a).1 (H.play a) z.1 c) s d n (fun i _ => step i) ?_
  intro v u init path
  exact ((F.accept_iff _ _ _).mp (H.fair v u (init.trans start) path)).1 c

theorem pass (k : Nat) (q : Nat → Cell H) (δ : Word.Ray) (init : q 0 = root H)
    (step : ∀ i, q (i+1) = next H k (q i) (δ i)) :
    F.Pass (fun i => (H.pos (q i).1).1) (fun i => H.play (q i).1) δ
      H.states.elems.length k := by
  let s (i : Nat) := (q i).1
  let d (i : Nat) := branch H k (q i) (δ i)
  let op (c : Fin F.ns) (i : Nat) := cmd H (q i) (δ i) c
  let on (c : Fin F.ns) (i : Nat) := (H.pos (s i)).2 c
  have start : s 0 = H.start := congrArg Prod.fst init
  have ste (i) : s (i+1) = H.update (s i) (d i) := congrArg Prod.fst (step i)
  have act (c) : on c 0 = true := by
    unfold on
    rw [start,H.init]
    rfl
  have value (c : Fin F.ns) (n) : (q n).2 c = sCount (op c) n := by
    induction n with
    | zero => rw [init]; rfl
    | succ n ih =>
      rw [step]
      change Sharp.advance (op c n) ((q n).2 c) = _
      rw [ih,sCount]
      cases op c n <;> rfl
  have trackstep (c) (i) :
      on c (i+1) = track (op c i) (on c i) (decide (k ≤ sCount (op c) i)) := by
    unfold on
    erw [ste,H.step,← value]
    rfl
  have obj := (F.accept_iff _ _ _).mp (H.fair s d start ste)
  obtain ⟨ps,pb⟩ := obj.2 (fun c => active_quiet k (act c) (trackstep c))
  refine ⟨ps,pb,?_,uniform H s d start ste⟩
  intro c n checked
  have off : on c n = false :=
    ((F.can_iff).mp (H.legal (s n))).2 (δ n) c checked
  exact Nat.lt_of_not_ge (fun small => by
    have := (active_iff k (act c) (trackstep c) n).mpr small
    simp [off] at this)

end Build

open Build

theorem realizes (k : Nat) : F.Realizes x H.states.elems.length k
    (fun a => (H.pos (atNode H k a).1).1) (fun a => H.play (atNode H k a).1) := by
  let q := atNode H k
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg Prod.fst H.init
  · exact fun a => ((F.can_iff).mp (H.legal (q a).1)).1
  · intro a d
    dsimp only [q]
    rw [at_child]
    exact congrArg Prod.fst (H.step (atNode H k a).1 (branch H k (atNode H k a) d))
  · intro δ
    apply pass H k (fun i => q (Odd.pref δ i)) δ rfl
    intro i
    rw [Odd.pref_succ]
    exact at_child ..

theorem of_eve (k : Nat) : F.Witness x H.states.elems.length k :=
  ⟨_,_,realizes H k⟩

end Index.Limit.Task
