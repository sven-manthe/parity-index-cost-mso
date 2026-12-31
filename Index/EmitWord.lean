import Index.Emitter

namespace Index.Factor.Word
open Odd
variable {G : Game} {m : Nat}

inductive MachineState (G : Game) (m : Nat)
  | seek
  | first (x : Frame G m)
  | current (x : Frame G m)
  | done

private def frames (G : Game) (m : Nat) : List (Frame G m) :=
  (List.finRange G.states).flatMap fun q =>
  (List.finRange m).flatMap fun k =>
  (List.finRange G.moves).flatMap fun u =>
  (List.finRange (G.width+1)).map fun l => ⟨q,k,(u,l)⟩

private theorem mem_frames (x : Frame G m) : x ∈ frames G m := by
  rcases x with ⟨q,k,u,l⟩
  simp only [frames,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  exact ⟨q,k,u,l,rfl⟩

private def listing (G : Game) (m : Nat) : Listing (MachineState G m) :=
  ⟨[.seek,.done] ++ (frames G m).flatMap (fun x => [.first x,.current x]),by
    intro x
    cases x with
    | seek | done => simp
    | first x | current x =>
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨x,mem_frames x,by simp⟩⟩

open MachineState

private def begins (i : Fin m) (a : Symbol G m) (x : Frame G m) :=
  a.marked x.q && decide (x.mem = i)

private def move (a : Symbol G m) (x : Frame G m) : MachineState G m → Bool
  | current y =>
    haveI (r : Reply G) : Decidable (Word.step a x y r) := by
      unfold Word.step
      infer_instance
    decide (∃ r, Word.step a x y r)
  | done =>
    haveI : Decidable (Word.stop a x) := by
      unfold Word.stop
      infer_instance
    decide (Word.stop a x)
  | _ => false

private def permitted (i : Fin m) (p : MachineState G m) (a : Symbol G m)
    (q : MachineState G m) : Bool :=
  match p,q with
  | seek,seek | seek,first _ | done,done => true
  | first x,q => begins i a x && move a x q
  | current x,q => move a x q
  | _,_ => false

private def emission (p : MachineState G m) (a : Symbol G m)
    (q : MachineState G m) : Option (Nat × Nat) :=
  match p,q with
  | first x,current _ | current x,current _ => some (emits a x)
  | _,_ => none

private def color (p : MachineState G m) (a : Symbol G m) (q : MachineState G m) : Nat :=
  match p with
  | seek => 1
  | _ => ((emission p a q).getD (0,0)).2

/-- Only the search phase has odd padding. The first marked frame
consumes the letter on its outgoing edge. Terminal edges emit no pair. -/
def machine (G : Game) (i : Fin m) : Emitter (Symbol G m) where
  Q := MachineState G m
  states := listing G m
  initial
    | seek | first _ => true
    | _ => false
  legal := permitted i
  priority := color
  output := emission

private theorem begins_iff {i : Fin m} {a : Symbol G m} {x : Frame G m} :
    begins i a x = true ↔ a.marked x.q ∧ x.mem = i := by
  simp [begins]

private theorem trace_succ (i : Fin m) (s : Input G m) (q : Nat → MachineState G m) (n : Nat) :
    (machine G i).trace s q (n+1) = (machine G i).trace s q n ++
      ((machine G i).output (q n) (s n) (q (n+1))).toList := by
  simp [Emitter.trace,List.range_succ,List.filterMap_append]
  change List.filterMap _ [n] = _
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases (machine G i).output (q n) (s n) (q (n+1)) <;> rfl

private theorem trace_prefix {i : Fin m} {s : Input G m} {q : Nat → MachineState G m}
    {k : Nat} (pre : ∀ j < k, q j = seek) :
    ∀ n ≤ k, (machine G i).trace s q n = [] := by
  intro n
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro hn
    rw [trace_succ, ih (by omega)]
    simp [machine,pre n (by omega),emission]

private theorem trace_steps {i : Fin m} {s : Input G m} {q : Nat → MachineState G m}
    {k n : Nat} (pre : ∀ j < k, q j = seek) {x : Guess G m}
    (out : ∀ j < n, emission (q (k+j)) (s (k+j)) (q (k+j+1)) = some (emits (s (k+j)) (x j))) :
    (machine G i).trace s q (k+n) = pref (fun j => emits (s (k+j)) (x j)) n := by
  induction n with
  | zero => exact trace_prefix pre k (by omega)
  | succ n ih =>
    rw [← Nat.add_assoc,trace_succ,ih (fun j hj => out j (by omega)),pref_succ]
    change _ ++ (emission (q (k+n)) (s (k+n)) (q (k+n+1))).toList = _
    rw [out n (by omega)]
    rfl

private def active (x : Guess G m) (j : Nat) : MachineState G m :=
  if j = 0 then first (x j) else current (x j)

private theorem active_move {i : Fin m} {a : Symbol G m} {x : Guess G m} {j : Nat}
    {y : MachineState G m} (ok : permitted i (active x j) a y = true) :
    move a (x j) y = true := by
  cases j with
  | zero => exact (Bool.and_eq_true_iff.mp ok).2
  | succ j => exact ok

private theorem active_step {i : Fin m} {a : Symbol G m} {x : Guess G m} {j : Nat}
    {y : MachineState G m} (ok : permitted i (active x j) a y = true) (nd : y ≠ done) :
    ∃ next, y = current next ∧ ∃ r, Word.step a (x j) next r := by
  have hm := active_move ok
  cases y with
  | seek | first _ => contradiction
  | done => exact False.elim (nd rfl)
  | current next => exact ⟨next,rfl,by simpa [move] using hm⟩

private theorem active_emit (s : Input G m) (q : Nat → MachineState G m)
    (x : Guess G m) (k j : Nat) (here : q (k+j) = active x j)
    (next : q (k+(j+1)) = active x (j+1)) :
    emission (q (k+j)) (s (k+j)) (q (k+j+1)) = some (emits (s (k+j)) (x j)) := by
  rw [here,show k+j+1 = k+(j+1) by omega,next]
  cases j <;> rfl

private theorem active_color (s : Input G m) (q : Nat → MachineState G m)
    (x : Guess G m) (k j : Nat) (here : q (k+j) = active x j)
    (next : q (k+(j+1)) = active x (j+1)) :
    color (q (k+j)) (s (k+j)) (q (k+j+1)) = (emits (s (k+j)) (x j)).2 := by
  rw [here,show k+j+1 = k+(j+1) by omega,next]
  cases j <;> rfl

private theorem eventually_even {p : Nat → Nat} (k : Nat) (tail : ∀ j ≥ k, p j = 0) :
    MaxEven p :=
  ⟨0,rfl,fun n => ⟨max n k,Nat.le_max_left ..,tail _ (Nat.le_max_right ..)⟩,
    k,fun j hj => Nat.le_of_eq (tail j hj)⟩

private theorem good_suffix {p : Nat → Nat} {f : Nat → Nat × Nat} (k : Nat)
    (eq : ∀ j, p (k+j) = (f j).2) : MaxEven p ↔ good f := by
  constructor
  · rintro ⟨e,even,rec,bnd,all⟩
    refine ⟨e,even,?_,bnd,?_⟩
    · intro n
      obtain ⟨j,hj,h⟩ := rec (k+n)
      have ej : k+(j-k) = j := by omega
      exact ⟨j-k,by omega,by rw [← eq,ej,h]⟩
    · intro j hj
      rw [← eq]
      exact all _ (by omega)
  · rintro ⟨e,even,rec,bnd,all⟩
    refine ⟨e,even,?_,k+bnd,?_⟩
    · intro n
      obtain ⟨j,hj,h⟩ := rec n
      exact ⟨k+j,by omega,by rw [eq,h]⟩
    · intro j hj
      have ej : k+(j-k) = j := by omega
      rw [← ej,eq]
      exact all _ (by omega)

private theorem first_found {i : Fin m} {s : Input G m} {q : Nat → MachineState G m}
    (path : (machine G i).path s q) (par : MaxEven (fun j => color (q j) (s j) (q (j+1)))) :
    ∃ k x, (∀ j < k, q j = seek) ∧ q k = first x := by
  classical
  have ex : ∃ k, q k ≠ seek := by
    apply Classical.byContradiction
    intro absent
    have seekAt (j : Nat) : q j = seek := by
      apply Classical.byContradiction
      intro ne
      exact absent ⟨j,ne⟩
    obtain ⟨e,even,rec,_⟩ := par
    obtain ⟨j,_,hj⟩ := rec 0
    change color (q j) (s j) (q (j+1)) = e at hj
    rw [seekAt j] at hj
    change 1 = e at hj
    omega
  obtain ⟨k,atK,minimal⟩ := Round.least_nat ex
  have pre (j : Nat) (hj : j < k) : q j = seek := by
    apply Classical.byContradiction
    intro ne
    exact (by omega : ¬ k ≤ j) (minimal j ne)
  have shape : ∃ x, q k = first x := by
    cases k with
    | zero =>
      have init := path.1
      cases e : q 0 with
      | seek => exact False.elim (atK e)
      | first x => exact ⟨x,rfl⟩
      | current _ | done =>
        change (machine G i).initial (q 0) = true at init
        rw [e] at init
        contradiction
    | succ k =>
      have step := path.2 k
      change permitted i (q k) (s k) (q (k+1)) = true at step
      rw [pre k (by omega)] at step
      cases e : q (k+1) with
      | seek => exact False.elim (atK e)
      | first x => exact ⟨x,rfl⟩
      | current _ | done => rw [e] at step; contradiction
  obtain ⟨x,eq⟩ := shape
  exact ⟨k,x,pre,eq⟩

private def frameOr (x₀ : Frame G m) : MachineState G m → Frame G m
  | first x | current x => x
  | _ => x₀

private theorem from_machine {s : Input G m} {i : Fin m} {h : Nat} :
    (machine G i).cap G s h → search s i h := by
  classical
  rintro ⟨q,path,par,lowTrace⟩
  obtain ⟨k,x₀,pre,atK⟩ := first_found path par
  let x : Guess G m := fun j => frameOr x₀ (q (k+j))
  have zero : x 0 = x₀ := by simp [x,atK,frameOr]
  have here (j : Nat) (before : ∀ l ≤ j, q (k+l) ≠ done) : q (k+j) = active x j := by
    induction j with
    | zero => simpa [active,zero] using! atK
    | succ j ih =>
      have leg := path.2 (k+j)
      change permitted i (q (k+j)) (s (k+j)) (q (k+j+1)) = true at leg
      rw [ih (fun l hl => before l (by omega))] at leg
      have nd := before (j+1) (by omega)
      rw [← Nat.add_assoc] at nd
      obtain ⟨y,atY,_⟩ := active_step leg nd
      rw [Nat.add_assoc] at atY
      simp [x,active,atY,frameOr]; rfl
  have begin := path.2 k
  change permitted i (q k) (s k) (q (k+1)) = true at begin
  rw [atK] at begin
  have check : begins i (s k) x₀ = true := (Bool.and_eq_true_iff.mp begin).1
  obtain ⟨mark,mem⟩ := begins_iff.mp check
  refine ⟨k,x,?_,?_,?_⟩
  · simpa [zero] using mark
  · exact (congrArg Frame.mem zero).trans mem
  have stepAt (j : Nat) (before : ∀ l ≤ j+1, q (k+l) ≠ done) :
      ∃ r, Word.step (s (k+j)) (x j) (x (j+1)) r := by
    have leg := path.2 (k+j)
    change permitted i (q (k+j)) (s (k+j)) (q (k+j+1)) = true at leg
    rw [Nat.add_assoc,here j (fun l hl => before l (by omega)),here (j+1) before] at leg
    have ok := active_move leg
    simpa [active,move] using ok
  have lowAt (n : Nat) (before : ∀ l ≤ n, q (k+l) ≠ done) :
      low G h (pref (fun j => emits (s (k+j)) (x j)) n) := by
    rw [← trace_steps pre (fun j hj => active_emit s q x k j
      (here j (fun l hl => before l (by omega))) (here (j+1) (fun l hl => before l (by omega))))]
    exact lowTrace (k+n)
  by_cases ends : ∃ j, q (k+j) = done
  · obtain ⟨j,eq,minimal⟩ := Round.least_nat ends
    cases j with
    | zero => simp [atK] at eq
    | succ n =>
      have bef (l : Nat) (hl : l ≤ n) : q (k+l) ≠ done :=
        fun e => (by omega : ¬ n+1 ≤ l) (minimal l e)
      have leg := path.2 (k+n)
      change permitted i (q (k+n)) (s (k+n)) (q (k+n+1)) = true at leg
      rw [Nat.add_assoc,eq,here n bef] at leg
      exact .inl ⟨n,by simpa [move] using active_move leg,
        fun j hj => stepAt j (fun l hl => bef l (by omega)),lowAt n bef⟩
  · have bef (l : Nat) := fun e : q (k+l) = done => ends ⟨l,e⟩
    exact .inr ⟨fun j => stepAt j (fun l _ => bef l),fun n => lowAt n (fun l _ => bef l),
      (good_suffix k (fun j => active_color s q x k j
        (here j (fun l _ => bef l)) (here (j+1) (fun l _ => bef l)))).mp par⟩

private def within (limit : Option Nat) (j : Nat) : Prop :=
  match limit with
  | none => True
  | some n => j ≤ n

private instance decWithin (limit : Option Nat) (j : Nat) : Decidable (within limit j) := by
  cases limit <;> unfold within <;> infer_instance

private theorem within_zero (limit : Option Nat) : within limit 0 := by
  cases limit <;> simp [within]

private theorem within_mono {limit : Option Nat} {j l : Nat} (hj : within limit j)
    (hl : l ≤ j) : within limit l := by
  cases limit with
  | none => trivial
  | some _ => exact Nat.le_trans hl hj

private def plan (x : Guess G m) (k : Nat) (limit : Option Nat) (j : Nat) : MachineState G m :=
  if j < k then seek
  else if within limit (j-k) then active x (j-k) else done

private theorem plan_pre (x : Guess G m) (k : Nat) (limit : Option Nat)
    {j : Nat} (lt : j < k) : plan x k limit j = seek := by
  simp [plan,lt]

private theorem plan_run (x : Guess G m) (k : Nat) {limit : Option Nat}
    {j : Nat} (hj : within limit j) : plan x k limit (k+j) = active x j := by
  simp [plan,hj,show ¬ k+j < k by omega]

private theorem plan_done (x : Guess G m) (k : Nat) {limit : Option Nat}
    {j : Nat} (hj : ¬ within limit j) : plan x k limit (k+j) = done := by
  simp [plan,hj,show ¬ k+j < k by omega]

private theorem plan_path {s : Input G m} {i : Fin m} {x : Guess G m} {k : Nat} {limit : Option Nat}
    (mark : begins i (s k) (x 0) = true)
    (advance : ∀ j, within limit (j+1) → ∃ r, Word.step (s (k+j)) (x j) (x (j+1)) r)
    (finish : ∀ j, within limit j → ¬within limit (j+1) → Word.stop (s (k+j)) (x j)) :
    (machine G i).path s (plan x k limit) := by
  constructor
  · cases k with
    | zero => rw [show (0 : Nat) = 0+0 by rfl,plan_run x 0 (within_zero limit)]; rfl
    | succ k => rw [plan_pre x _ _ (by omega)]; rfl
  · intro l
    change permitted i (plan x k limit l) (s l) (plan x k limit (l+1)) = true
    by_cases pre : l < k
    · rw [plan_pre x _ _ pre]
      by_cases still : l+1 < k
      · rw [plan_pre x _ _ still]; rfl
      · rw [show l+1=k+0 by omega,plan_run x k (within_zero limit)]; rfl
    · obtain ⟨j,rfl⟩ : ∃ j, l = k+j := ⟨l-k,by omega⟩
      rw [Nat.add_assoc]
      by_cases more : within limit (j+1)
      · rw [plan_run x k (within_mono more (by omega : j ≤ j+1)),plan_run x k more]
        have st := advance j more
        cases j with
        | zero => simpa [active,permitted,move,mark] using st
        | succ j => simpa [active,permitted,move] using st
      · rw [plan_done x k more]
        by_cases last : within limit j
        · rw [plan_run x k last]
          have stop := finish j last more
          cases j with
          | zero => simpa [active,permitted,move,mark] using stop
          | succ j => simpa [active,permitted,move] using stop
        · rw [plan_done x k last]; rfl

private theorem trace_stable {i : Fin m} {s : Input G m} {q : Nat → MachineState G m}
    {n : Nat} (silent : ∀ j ≥ n, emission (q j) (s j) (q (j+1)) = none) (l : Nat) :
    (machine G i).trace s q (n+l) = (machine G i).trace s q n := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [← Nat.add_assoc, trace_succ, ih]
    change _ ++ (emission (q (n+l)) (s (n+l)) (q (n+l+1))).toList = _
    rw [silent (n+l) (by omega)]
    simp

private theorem low_nil (G : Game) (h : Nat) : low G h [] := by
  intro p e odd even u v eq
  have eu : u = [] := (List.append_eq_nil_iff.mp eq.symm).1
  subst u
  exact Nat.zero_le _

private theorem low_pref {f : Nat → Nat × Nat} {n l h : Nat} (hl : l ≤ n)
    (ok : low G h (pref f n)) : low G h (pref f l) := by
  intro p e odd even u v cut
  have take : (pref f n).take l = pref f l := by
    simp [pref,← List.map_take,List.take_range,Nat.min_eq_left hl]
  apply ok p e odd even u (v ++ (pref f n).drop l)
  have := List.take_append_drop l (pref f n)
  rw [take,cut,List.append_assoc] at this
  exact this.symm

private theorem plan_trace {s : Input G m} {i : Fin m} {x : Guess G m} {k : Nat}
    {limit : Option Nat} {n : Nat} (hn : within limit n) :
    (machine G i).trace s (plan x k limit) (k+n) = pref (fun j => emits (s (k+j)) (x j)) n :=
  trace_steps (fun _ hj => plan_pre x k limit hj) (fun j hj =>
    active_emit s _ x k j (plan_run x k (within_mono hn (by omega)))
      (plan_run x k (within_mono hn (by omega))))

private theorem to_machine {s : Input G m} {i : Fin m} {h : Nat} :
    search s i h → (machine G i).cap G s h := by
  rintro ⟨k,x,mark,mem,casesAt⟩
  have markOk : begins i (s k) (x 0) = true := begins_iff.mpr ⟨mark,mem⟩
  rcases casesAt with fin | inf
  · obtain ⟨n,stop,steps,safe⟩ := fin
    let limit := some n
    let q := plan x k limit
    have padded (j : Nat) (hj : n < j) : q (k+j) = done :=
      plan_done x k (show ¬ j ≤ n by omega)
    refine ⟨q,plan_path markOk (fun j hj => steps j (by
      change j+1 ≤ n at hj
      omega)) (fun j hj hn => ?_),?_,?_⟩
    · change j ≤ n at hj
      change ¬ j+1 ≤ n at hn
      have eq : j = n := by omega
      subst j
      exact stop
    · apply eventually_even (k+n+1)
      intro l hl
      have eq : l = k+(l-k) := by omega
      change color (q l) (s l) (q (l+1)) = 0
      rw [show q l = done by rw [eq]; exact padded _ (by omega)]
      rfl
    · intro l
      by_cases pre : l < k
      · rw [trace_prefix (fun _ hj => plan_pre x k limit hj) l (by omega)]
        exact low_nil G h
      · obtain ⟨j,rfl⟩ : ∃ j, l = k+j := ⟨l-k,by omega⟩
        by_cases short : j ≤ n
        · rw [plan_trace (show within limit j from short)]
          exact low_pref short safe
        · have silent (a : Nat) (ha : k+n ≤ a) :
              emission (q a) (s a) (q (a+1)) = none := by
            obtain ⟨b,rfl⟩ : ∃ b, a = k+b := ⟨a-k,by omega⟩
            rw [Nat.add_assoc,padded (b+1) (by omega)]
            cases q (k+b) <;> rfl
          rw [show k+j = (k+n)+(j-n) by omega,trace_stable silent,
            plan_trace (show within limit n from Nat.le_refl n)]
          exact safe
  · obtain ⟨steps,safe,par⟩ := inf
    let q := plan x k none
    refine ⟨q,plan_path markOk (fun j _ => steps j) (fun _ _ hn => False.elim (hn trivial)),?_,?_⟩
    · exact (good_suffix k (fun j => active_color s q x k j
        (plan_run x k (limit := none) (j := j) trivial)
        (plan_run x k (limit := none) (j := j+1) trivial))).mpr par
    · intro l
      by_cases pre : l < k
      · rw [trace_prefix (fun _ hj => plan_pre x k none hj) l (by omega)]
        exact low_nil G h
      · obtain ⟨j,rfl⟩ : ∃ j, l = k+j := ⟨l-k,by omega⟩
        rw [plan_trace (limit := none) (n := j) trivial]
        exact safe j

/-- The finite emitter realizes search on arbitrary input words, including
an immediate stop at the mark and a zero-length search prefix. -/
theorem machine_iff (s : Input G m) (i : Fin m) (h : Nat) :
    (machine G i).cap G s h ↔ search s i h :=
  ⟨from_machine,to_machine⟩

end Index.Factor.Word
