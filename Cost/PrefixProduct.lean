import Cost.PrefixClause
import Index.Limit.Muller

namespace Cost.BTree
open Index Index.Factor
open Index.Factor.Odd (pref)
open Index.Limit

variable {l : Nat} (B C : Cost.BTree l)

namespace Product

abbrev Color := B.Priority × C.Priority
abbrev Symbol := Color B C × Unit × Unit

def symbols : Listing (Symbol B C) :=
  .prod (.prod (.fin _) (.fin _)) (.prod ⟨[()],by simp⟩ ⟨[()],by simp⟩)

def objective (m : Symbol B C → Bool) :=
  recParity (symbols B C) m (fun x => x.1.1.val) &&
    recParity (symbols B C) m (fun x => x.1.2.val)

abbrev arena : Arena where
  V := Color B C
  U := Unit
  D := Unit
  defaultD := ()
  vertices := .prod (.fin _) (.fin _)
  moves := ⟨[()],by simp⟩
  dirs := ⟨[()],by simp⟩
  eq := inferInstance
  eqU := inferInstance
  eqD := inferInstance
  legal _ _ := true
  next v _ _ := v
  acc := objective B C

abbrev Mem := Monitor.State (arena B C)
abbrev Q := B.Q × C.Q × Mem B C
abbrev U := B.U × C.U

def stateList : Listing (Q B C) :=
  .prod (.fin _) (.prod (.fin _) (Monitor.states (arena B C)))

def moveList : Listing (U B C) := .prod (.fin _) (.fin _)

def stateEq : DecidableEq (Q B C) :=
  letI := Monitor.stateEq (arena B C)
  inferInstanceAs (DecidableEq (B.Q × C.Q × Mem B C))

def advance (q : Q B C) (a : Fin l) (u : U B C) (d : Bool) : Q B C :=
  (B.target a q.1 u.1 d,C.target a q.2.1 u.2 d,
    Monitor.step (arena B C) q.2.2 ((B.color a q.1 u.1 d,C.color a q.2.1 u.2 d),(),()))

def cap := (Monitor.symbols (arena B C)).elems.length

theorem priority_bound (s : Mem B C) : Monitor.pr (arena B C) s < 2*(cap B C+1) := by
  have := List.length_filter_le s.2 (Monitor.symbols (arena B C)).elems
  unfold Monitor.pr Monitor.score cap
  split <;> omega

def machine : Cost.BTree l :=
  letI := stateEq B C
  letI := Monitor.stateEq (arena B C)
  { states := (stateList B C).elems.length
    actions := (moveList B C).elems.length
    digits := B.digits + C.digits
    pairs := cap B C
    initial := fun i =>
      let q := (stateList B C).read i
      B.initial q.1 && C.initial q.2.1 && decide (q.2.2 = Monitor.start (arena B C))
    enabled := fun a i j =>
      let q := (stateList B C).read i
      let u := (moveList B C).read j
      B.enabled a q.1 u.1 && C.enabled a q.2.1 u.2
    target := fun a i j d => (stateList B C).code
      (advance B C ((stateList B C).read i) a ((moveList B C).read j) d)
    color := fun _ i _ _ => ⟨_,priority_bound B C ((stateList B C).read i).2.2⟩
    ops := fun a i j d =>
      let q := (stateList B C).read i
      let u := (moveList B C).read j
      Fin.addCases (B.ops a q.1 u.1 d) (C.ops a q.2.1 u.2 d) }

theorem accept_iff (v : Nat → Color B C) :
    (arena B C).Accept v (fun _ => ()) (fun _ => ()) ↔
      MaxEven (fun i => (v i).1.val) ∧ MaxEven (fun i => (v i).2.val) := by
  classical
  have ortho (m : Symbol B C → Bool) (seen : Recurs (fun i => (v i,(),())) m) :
      objective B C m = true ↔
        MaxEven (fun i => (v i).1.val) ∧ MaxEven (fun i => (v i).2.val) := by
    simp only [objective,Bool.and_eq_true,recParity_iff _ seen]
  constructor
  · rintro ⟨m,seen,good⟩
    exact (ortho m seen).mp good
  · intro good
    let m : Symbol B C → Bool := fun x => decide (Index.Round.Often (fun i => (v i,(),()) = x))
    have seen : Recurs (fun i => (v i,(),())) m := by intro x; simp [m]
    exact ⟨m,seen,(ortho m seen).mpr good⟩

theorem monitor_iff (v : Nat → Color B C) (s : Nat → Mem B C)
    (step : ∀ i, s (i+1) = Monitor.step (arena B C) (s i) (v i,(),())) :
    MaxEven (fun i => Monitor.pr (arena B C) (s i)) ↔
      MaxEven (fun i => (v i).1.val) ∧ MaxEven (fun i => (v i).2.val) := by
  exact (Iff.intro (fun h _ => h) (fun h => h false)).trans
    ((Monitor.fair_iff step).trans (accept_iff B C v))
theorem low_iff (t : InputTree l) (b : Nat) :
    (machine B C).low t b ↔ B.low t b ∧ C.low t b := by
  letI := stateEq B C
  constructor
  · rintro ⟨R⟩
    let q a := (stateList B C).read (R.q a)
    let u a := (moveList B C).read (R.a a)
    have step a d : q (a++[d]) = advance B C (q a) (t a) (u a) d := by
      change (stateList B C).read (R.q (a++[d])) = _
      rw [R.step]
      exact Listing.read_code _ _
    have upd a d i : R.count (a++[d]) i =
        (Fin.addCases (motive := fun _ => BOp) (B.ops (t a) (q a).1 (u a).1 d) (C.ops (t a) (q a).2.1 (u a).2 d) i).apply
          (R.count a i) := congrFun (R.update a d) i
    have par (δ : Word.Ray) :=
      (monitor_iff B C (fun i => (B.color (t (pref δ i)) (q (pref δ i)).1 (u (pref δ i)).1 (δ i),
        C.color (t (pref δ i)) (q (pref δ i)).2.1 (u (pref δ i)).2 (δ i)))
      (fun i => (q (pref δ i)).2.2)
      (fun i => by rw [Odd.pref_succ,step]; rfl)).mp (R.parity δ)
    have start := Bool.and_eq_true_iff.mp R.init
    have inits := Bool.and_eq_true_iff.mp start.1
    have legal a := Bool.and_eq_true_iff.mp (R.legal a)
    refine ⟨⟨{
      q := fun a => (q a).1
      a := fun a => (u a).1
      count := fun a k => R.count a (Fin.castAdd C.digits k)
      init := inits.1
      zero := by funext i; rw [R.zero]
      legal := fun a => (legal a).1
      step := fun a d => congrArg Prod.fst (step a d)
      update := ?_
      cap := fun a k => R.cap a (Fin.castAdd C.digits k)
      parity := fun δ => (par δ).1
    }⟩,⟨{
      q := fun a => (q a).2.1
      a := fun a => (u a).2
      count := fun a k => R.count a (Fin.natAdd B.digits k)
      init := inits.2
      zero := by funext i; rw [R.zero]
      legal := fun a => (legal a).2
      step := fun a d => congrArg (fun q => q.2.1) (step a d)
      update := ?_
      cap := fun a k => R.cap a (Fin.natAdd B.digits k)
      parity := fun δ => (par δ).2
    }⟩⟩
    · intro a d
      funext i
      simpa only [Fin.addCases_left,Counter.act] using upd a d (Fin.castAdd C.digits i)
    · intro a d
      funext i
      simpa only [Fin.addCases_right,Counter.act] using upd a d (Fin.natAdd B.digits i)
  · rintro ⟨⟨R⟩,⟨S⟩⟩
    let p a d := (B.color (t a) (R.q a) (R.a a) d,C.color (t a) (S.q a) (S.a a) d)
    let memory := Cost.Prefix.addressRun (Monitor.start (arena B C))
      (fun a m d => Monitor.step (arena B C) m (p a d,(),()))
    have nextMem a d : memory (a++[d]) = Monitor.step (arena B C) (memory a) (p a d,(),()) :=
      Cost.Prefix.addressRun_child _ _ a d
    let q a : Q B C := (R.q a,S.q a,memory a)
    let u a : U B C := (R.a a,S.a a)
    let count a : Fin (B.digits+C.digits) → Nat := Fin.addCases (R.count a) (S.count a)
    refine ⟨{
      q := fun a => (stateList B C).code (q a)
      a := fun a => (moveList B C).code (u a)
      count := count
      init := ?_
      zero := ?_
      legal := ?_
      step := ?_
      update := ?_
      cap := ?_
      parity := ?_
    }⟩
    · simp [machine,q,memory,Cost.Prefix.addressRun,R.init,S.init]
    · funext i
      exact Fin.addCases (motive := fun i => count [] i = 0)
        (fun k => by simp [count,R.zero]) (fun k => by simp [count,S.zero]) i
    · intro a
      simp [machine,q,u,R.legal,S.legal]
    · intro a d
      change (stateList B C).code (q (a++[d])) = (stateList B C).code
        (advance B C ((stateList B C).read ((stateList B C).code (q a))) (t a)
          ((moveList B C).read ((moveList B C).code (u a))) d)
      simp only [Listing.read_code]
      exact congrArg (stateList B C).code (Prod.ext (R.step a d) (Prod.ext (S.step a d) (nextMem a d)))
    · intro a d
      funext i
      change count (a++[d]) i = (Fin.addCases (motive := fun _ => BOp)
        (B.ops (t a) (((stateList B C).read ((stateList B C).code (q a))).1)
          ((moveList B C).read ((moveList B C).code (u a))).1 d)
        (C.ops (t a) (((stateList B C).read ((stateList B C).code (q a))).2.1)
          ((moveList B C).read ((moveList B C).code (u a))).2 d) i).apply (count a i)
      simp only [Listing.read_code]
      exact Fin.addCases
        (fun k => by simpa [count,q,u,Counter.act] using congrFun (R.update a d) k)
        (fun k => by simpa [count,q,u,Counter.act] using congrFun (S.update a d) k) i
    · intro a i
      exact Fin.addCases (motive := fun i => count a i ≤ b)
        (fun k => by simpa [count] using R.cap a k)
        (fun k => by simpa [count] using S.cap a k) i
    · intro δ
      have monitor := (monitor_iff B C (fun i => p (pref δ i) (δ i)) (fun i => memory (pref δ i))
        (fun i => by rw [Odd.pref_succ,nextMem])).mpr ⟨R.parity δ,S.parity δ⟩
      simpa [machine,q] using monitor

end Product
end Cost.BTree

namespace Cost.Prefix
open Index Index.Factor

variable {l : Nat}

def trueB (l : Nat) : Cost.BTree l where
  states := 1
  actions := 1
  digits := 0
  pairs := 0
  initial _ := true
  enabled _ _ _ := true
  target _ _ _ _ := 0
  color _ _ _ _ := 0
  ops _ _ _ _ k := Fin.elim0 k

theorem trueB_low (t : InputTree l) (b : Nat) : (trueB l).low t b := by
  refine ⟨{
    q := fun _ => (0 : Fin 1)
    a := fun _ => (0 : Fin 1)
    count := fun _ _ => 0
    init := rfl
    zero := rfl
    legal := fun _ => rfl
    step := fun _ _ => rfl
    update := fun _ _ => funext (fun k => Fin.elim0 k)
    cap := fun _ k => Fin.elim0 k
    parity := fun δ => ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩
  }⟩

def clauseProduct (xs : List (Cost.BTree l)) : Cost.BTree l :=
  xs.foldr Cost.BTree.Product.machine (trueB l)

theorem clauseProduct_iff (xs : List (Cost.BTree l)) (t : InputTree l) (b : Nat) :
    (clauseProduct xs).low t b ↔ ∀ B ∈ xs, B.low t b := by
  induction xs with
  | nil => exact ⟨by simp,fun _ => trueB_low t b⟩
  | cons B xs ih =>
    rw [show clauseProduct (B::xs) = Cost.BTree.Product.machine B (clauseProduct xs) from rfl,
      Cost.BTree.Product.low_iff,ih]
    simp

structure ClauseComparison (l : Nat) where
  machine : Cost.BTree l
  holds : InputTree l → Nat → Prop
  correction : Nat → Nat
  monotone : ∀ t a b, a ≤ b → holds t a → holds t b
  correction_mono : ∀ a b, a ≤ b → correction a ≤ correction b
  exact_to_low : ∀ t b, holds t b → machine.low t b
  low_to_corrected : ∀ t b, machine.low t b → holds t (correction b)

private theorem correction_le_max (xs : List (ClauseComparison l)) (b : Nat) {C : ClauseComparison l}
    (here : C ∈ xs) : C.correction b ≤ xs.foldr (fun C n => max (C.correction b) n) b := by
  induction xs with
  | nil => cases here
  | cons D xs ih =>
    rcases List.mem_cons.mp here with rfl | mem
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)

def ClauseComparison.conjunction (xs : List (ClauseComparison l)) : ClauseComparison l where
  machine := clauseProduct (xs.map ClauseComparison.machine)
  holds := fun t b => ∀ C ∈ xs, C.holds t b
  correction := fun b => xs.foldr (fun C n => max (C.correction b) n) b
  monotone := fun t a b le h C mem => C.monotone t a b le (h C mem)
  correction_mono := fun a b le => by
    induction xs with
    | nil => exact le
    | cons C xs ih => exact Nat.max_le.mpr ⟨Nat.le_trans (C.correction_mono a b le) (Nat.le_max_left _ _), Nat.le_trans ih (Nat.le_max_right _ _)⟩
  exact_to_low := fun t b h => (clauseProduct_iff _ _ _).mpr (fun B mem => by
    obtain ⟨C,here,rfl⟩ := List.mem_map.mp mem
    exact C.exact_to_low t b (h C here))
  low_to_corrected := fun t b h C here => C.monotone t _ _ (correction_le_max xs b here)
    (C.low_to_corrected t b
        ((clauseProduct_iff _ _ _).mp h _ (List.mem_map_of_mem here)))

theorem AtLeast.weaken {a b : Nat} {P : Addr → Prop} (le : a ≤ b) (h : AtLeast b P) :
    AtLeast a P := by
  obtain ⟨x,inj,mem⟩ := h
  exact ⟨fun i => x (i.castLE le),fun i j eq =>
    Fin.ext (congrArg (fun x : Fin b => x.val) (inj _ _ eq)),fun i => mem (i.castLE le)⟩

/-- Package the verified last-block compiler for the conjunction
constructor and the subsequent quantifier blocks. -/
def ClauseVerifier.compiled {m r : Nat} {A : Aut m} {view : Fin m → Fin l} {lift : Fin l → Fin m}
    {hit : Fin r → Fin m → Prop} (K : ClauseVerifier A view lift hit) : ClauseComparison l where
  machine := BMonitor.machine K.ordinary
  holds := fun t b => ¬ Counterexample A view (lift ∘ t) hit (b+1)
  correction := fun b => clauseBound A (colors A hit) r (b+1)
  monotone := fun _ _ _ le h ⟨s,ρ,obs,accept,large⟩ =>
    h ⟨s,ρ,obs,accept,fun i => AtLeast.weaken (Nat.succ_le_succ le) (large i)⟩
  correction_mono := fun _ _ le => clauseBound_mono A (Nat.succ_le_succ le)
  exact_to_low := fun t b => (ClauseVerifier.comparison A view lift hit K t b).1
  low_to_corrected := fun t b => (ClauseVerifier.comparison A view lift hit K t b).2

end Cost.Prefix
