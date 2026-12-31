import Index.Limit.Digits

namespace Index.Limit.Task.Ordered
open Factor

variable {F : Task} {x : F.V} (H : F.arena.Eve (F.beginAt x)) (k : Nat)

abbrev Cell := H.S × Digits.Store F.ns k
def root : Cell H k := (H.start,Digits.zero F.ns k)

def ops (q : Cell H k) (d : Bool) : Digits.Actions F.ns := fun c =>
  activeOp (F.sop (H.pos q.1).1 (H.play q.1) d c) ((H.pos q.1).2 c)

def reply (q : Cell H k) (d : Bool) : F.Response :=
  (d,Digits.signal q.2 (ops H k q d))

def next (q : Cell H k) (d : Bool) : Cell H k :=
  (H.update q.1 (reply H k q d),Digits.next q.2 (ops H k q d))

def atNode (a : Addr) := a.foldl (next H k) (root H k)

theorem at_child (a : Addr) (d : Bool) :
    atNode H k (a++[d]) = next H k (atNode H k a) d := by simp [atNode]

theorem pass (q : Nat → Cell H k) (δ : Word.Ray) (init : q 0 = root H k)
    (step : ∀ i, q (i+1) = next H k (q i) (δ i)) :
    F.Pass (fun i => (H.pos (q i).1).1) (fun i => H.play (q i).1) δ
      H.states.elems.length k := by
  let s (i : Nat) := (q i).1
  let d (i : Nat) := reply H k (q i) (δ i)
  let z (i : Nat) := (q i).2
  let v (i : Nat) := ops H k (q i) (δ i)
  let op (c : Fin F.ns) (i : Nat) := F.sop (H.pos (s i)).1 (H.play (s i)) (δ i) c
  let on (c : Fin F.ns) (i : Nat) := (H.pos (s i)).2 c
  have start : s 0 = H.start := congrArg Prod.fst init
  have ste (i) : s (i+1) = H.update (s i) (d i) := congrArg Prod.fst (step i)
  have st (i) : z (i+1) = Digits.next (z i) (v i) := congrArg Prod.snd (step i)
  have zero : z 0 = Digits.zero F.ns k := congrArg Prod.snd init
  have mask (c) (i) :
      on c (i+1) = track (op c i) (on c i) (Digits.signal (z i) (v i) c) := by
    unfold on
    erw [ste,H.step]
    rfl
  have quiet (c) : Quiet (fun i => v i c) := by
    apply Digits.quiet z v st zero
    intro i inc drop
    change activeOp (op c i) (on c i) = _ at inc
    change activeOp (op c (i+1)) (on c (i+1)) = _
    rw [mask,drop]
    cases e : op c i <;> cases a : on c i <;> simp [e,a,activeOp,track] at *
  have obj := (F.accept_iff _ _ _).mp (H.fair s d start ste)
  obtain ⟨ps,pb⟩ := obj.2 quiet
  refine ⟨ps,pb,?_,Build.uniform H s d start ste⟩
  have perm (i) : Function.Injective (z i).1 := by
    induction i with
    | zero => rw [zero]; exact fun _ _ e => e
    | succ i ih => rw [st]; exact Digits.inj _ _ ih
  intro c n checked
  have good (j) : Digits.value (z j) c ≤ sCount (op c) j ∧
      (on c j = false → k < sCount (op c) j) := by
    induction j with
    | zero =>
      have live : on c 0 = true := by unfold on; rw [start,H.init]; rfl
      simp [live,zero,Digits.zero,Digits.value]
    | succ i ih =>
      rw [st,mask,show sCount (op c) (i+1) = Sharp.advance (op c i) (sCount (op c) i)
        by rw [sCount]; cases op c i <;> rfl]
      exact Digits.safe _ _ (perm i) c _ _ rfl _ ih.1 ih.2
  exact (good n).2 (((F.can_iff).mp (H.legal (s n))).2 (δ n) c checked)

theorem realizes : F.Realizes x H.states.elems.length k
    (fun a => (H.pos (atNode H k a).1).1) (fun a => H.play (atNode H k a).1) := by
  let q := atNode H k
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg Prod.fst H.init
  · exact fun a => ((F.can_iff).mp (H.legal (q a).1)).1
  · intro a d
    dsimp only [q]
    rw [at_child]
    exact congrArg Prod.fst (H.step (atNode H k a).1 (reply H k (atNode H k a) d))
  · intro δ
    apply pass H k (fun i => q (Odd.pref δ i)) δ rfl
    intro i
    rw [Odd.pref_succ]
    exact at_child ..

end Index.Limit.Task.Ordered
