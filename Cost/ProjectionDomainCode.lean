import Cost.ProjectionEffective

/-! A numerical input format for arbitrary deterministic safety domains.
The decoder is total and every finite safety table has a code. -/
namespace Cost.Projection.DomainCode
open Index Pilot Pilot.Tree.Joint
open Cost.Machine Cost.Machine.Shape

structure Table (l : Nat) where
  extra : Nat
  init : Fin (extra+1)
  check : Fin (extra+1) → Fin l → Bool
  next : Fin (extra+1) → Fin l → Bool → Fin (extra+1)

def Table.aut {l : Nat} (D : Table l) : Aut l where
  states := D.extra+1
  initial q := decide (q = D.init)
  priority _ := 0
  delta a q x y := D.check q a && decide (x = D.next q a false ∧ y = D.next q a true)

def Table.encode {l : Nat} (D : Table l) : Nat :=
  pack [D.extra,D.init.val,
    vec fun q => vec fun a => (D.check q a).toNat,
    vec fun q => vec fun a => dir fun r => (D.next q a r).val]

def bounded (extra n : Nat) : Fin (extra+1) :=
  ⟨min n extra,by have := Nat.min_le_right n extra; omega⟩

theorem bounded_eq (extra : Nat) (q : Fin (extra+1)) :
    bounded extra q.val = q :=
  Fin.ext (Nat.min_eq_left (by have := q.isLt; omega))

def unpackWith (l extra init checks next : Nat) : Table l where
  extra := extra
  init := bounded _ init
  check q a := priority (priority checks q.val) a.val == 1
  next q a d := bounded _ (priority (priority (priority next q.val) a.val) d.toNat)

def decode (l : Nat) (c : Nat) : Table l :=
  unpackWith l (priority c 0) (priority c 1) (priority c 2) (priority c 3)

private theorem unpack {l : Nat} (D : Table l) :
    priority D.encode 0 = D.extra ∧
    priority D.encode 1 = D.init.val ∧
    priority D.encode 2 = vec (fun q => vec fun a => (D.check q a).toNat) ∧
    priority D.encode 3 = vec (fun q => vec fun a => dir fun d => (D.next q a d).val) :=
  ⟨priority_eq _ _ (by simp),priority_eq _ _ (by simp),
    priority_eq _ _ (by simp),priority_eq _ _ (by simp)⟩

theorem decode_encode {l : Nat} (D : Table l) : decode l D.encode = D := by
  obtain ⟨n,i,ch,nx⟩ := unpack D
  rw [decode,n,i,ch,nx]
  cases D with
  | mk extra init check next =>
    change Table.mk extra (bounded extra init.val) _ _ = _
    simp only [vec_get,dir_get,bounded_eq]
    change Table.mk extra init (fun u a => (check u a).toNat == 1) next =
      Table.mk extra init check next
    congr 1
    funext u a
    cases check u a <;> rfl

def tableCode {l s : Nat} (q : Fin s) (check : Fin s → Fin l → Bool)
    (next : Fin s → Fin l → Bool → Fin s) : Nat :=
  pack [s-1,q.val,vec fun u => vec fun a => (check u a).toNat,
    vec fun u => vec fun a => dir fun r => (next u a r).val]

private theorem table_read {l s : Nat} (q : Fin s) (check : Fin s → Fin l → Bool)
    (next : Fin s → Fin l → Bool → Fin s) :
    (decode l (tableCode q check next)).aut = ({
      states := s
      initial := fun u => decide (u = q)
      priority := fun _ => 0
      delta := fun a u v w => check u a && decide (v = next u a false ∧ w = next u a true)
    } : Aut l) := by
  cases s with
  | zero => exact Fin.elim0 q
  | succ s =>
    change (decode l (Table.encode ⟨s,q,check,next⟩)).aut = _
    rw [decode_encode]
    rfl

def safetyCode {α : Type} (ls : Listing α) (A : Safety α) : Nat :=
  letI : DecidableEq A.S := A.eq
  tableCode (l := (alphabet ls).elems.length) (A.states.code A.init)
    (fun q a => A.check (A.states.read q) ((alphabet ls).read a))
    (fun q a d => A.states.code (A.next (A.states.read q) ((alphabet ls).read a) d))

theorem safety_read {α : Type} (ls : Listing α) (A : Safety α) :
    (decode (alphabet ls).elems.length (safetyCode ls A)).aut = safetyAut ls A := by
  exact table_read _ _ _

section Build
open Effective Pilot.Games
variable {α : Type} (ls : Listing α) (A : Root → Safety α) (C : SafetyCode A)

private local instance stateEq (x : Root) : DecidableEq (A x).S := (A x).eq

include C in
theorem safety_build : Builds env 1 (fun x => safetyCode ls (A x)) := by
  let l := (alphabet ls).elems.length
  have dim : Builds env 1 (fun x => (A x).states.elems.length) := Games.size C.present.lst
  have init := C.present.index C.init
  have checks : Builds env 1 (fun x => vec fun q => vec fun a =>
      ((A x).check ((A x).states.read q) ((alphabet ls).read a)).toNat) := by
    apply vector dim
    intro Y e n x h q hq
    have readState := vectorRead (C.present.lift h) hq
    apply vector (constant l)
    intro Z e' n' y hy a ha
    apply finite_switch a ha (fun j z =>
      ((A (x (y z))).check ((A (x (y z))).states.read (q (y z))) ((alphabet ls).read j)).toNat)
    intro j
    exact C.check (x ∘ y) (h.comp hy) ((alphabet ls).read j)
      (fun z => (A (x (y z))).states.read (q (y z))) (hy readState)
  have nexts : Builds env 1 (fun x => vec fun q => vec fun a => dir fun r =>
      ((A x).states.code ((A x).next ((A x).states.read q) ((alphabet ls).read a) r)).val) := by
    apply vector dim
    intro Y e n x h q hq
    have readState := vectorRead (C.present.lift h) hq
    apply vector (constant l)
    intro Z e' n' y hy a ha
    apply finite_switch a ha (fun j z => dir fun r =>
      ((A (x (y z))).states.code ((A (x (y z))).next
        ((A (x (y z))).states.read (q (y z))) ((alphabet ls).read j) r)).val)
    intro j
    have step (d : Bool) := (C.present.lift (h.comp hy)).index
      (C.next (x ∘ y) (h.comp hy) ((alphabet ls).read j) d
        (fun z => (A (x (y z))).states.read (q (y z))) (hy readState))
    exact (step false).succ.pair ((step true).succ.pair (constant 0))
  exact dim.pred.succ.pair (init.succ.pair (checks.succ.pair (nexts.succ.pair (constant 0))))

end Build

variable (p : List Pilot.Op) (m : Nat)

def searchFor {l w : Nat} (F : Source l w) (domain cutoff : Nat) : Bool :=
  F.boundSearch (decode l domain).aut cutoff

def search (domain cutoff : Nat) : Bool :=
  searchFor (exampleSource p m) domain cutoff

theorem search_iff (domain : Nat) :
    (∃ n, search p m domain n = true) ↔
      ∃ k, ∀ t, (decode (alphabet (TM.alphabet p m)).elems.length domain).aut.accepts t →
        ∃ X, ¬ (exampleMachine p m).high (Code.paired t X) k :=
  (exampleSource p m).boundSearch_iff _

theorem search_table_iff (domain : Table (alphabet (TM.alphabet p m)).elems.length) :
    (∃ n, search p m domain.encode n = true) ↔
      ∃ k, ∀ t, domain.aut.accepts t →
        ∃ X, ¬ (exampleMachine p m).high (Code.paired t X) k := by
  simpa only [decode_encode] using search_iff p m domain.encode

def family (x : Nat) : Nat :=
  safetyCode (TM.alphabet p m) (safety (singlesScans p m x))

theorem family_decode (x : Nat) :
    (decode (alphabet (TM.alphabet p m)).elems.length (family p m x)).aut =
      singlesAut p m x :=
  safety_read _ _

def problem (domain : Nat) :=
  ∃ k, ∀ t, (decode (alphabet (TM.alphabet p m)).elems.length domain).aut.accepts t →
    (exampleSource p m).project t k

theorem computed_search (domain : Nat) : problem p m domain ↔ ∃ n, search p m domain n = true :=
  (search_iff p m domain).symm

theorem family_problem (x : Nat) : problem p m (family p m x) ↔ Sentence (TM.system p m) x := by
  unfold problem
  rw [family_decode]
  exact example_boundedness p m x

open Effective in
theorem family_build : Builds env 1 (fun x => family p m x.down) :=
  safety_build (TM.alphabet p m) (fun x => safety (singlesScans p m x.down)) (SafetyCode.singles p m)

private def shifted (k : Nat) : Cmd → Cmd
  | .inc i => .inc (k+i)
  | .dec i => .dec (k+i)
  | .seq a b => .seq (shifted k a) (shifted k b)
  | .loop i b => .loop (k+i) (shifted k b)

private def splice (s : Store) (k : Nat) (t : Store) : Store :=
  fun i => if i < k then s i else t (i-k)

private theorem splice_high (s t : Store) (k i : Nat) : splice s k t (k+i) = t i := by
  simp [splice,show ¬ k+i < k by omega]

private theorem splice_put (s t : Store) (k i v : Nat) :
    splice s k (put t i v) = put (splice s k t) (k+i) v := by
  funext j
  by_cases low : j < k
  · have ne : j ≠ k+i := by omega
    simp [splice,put,low,ne]
  · have compare : j-k = i ↔ j = k+i := by omega
    simp [splice,put,low,compare]

private theorem run_shift {c : Cmd} {t u : Store} (h : Run c t u) (s : Store) (k : Nat) :
    Run (shifted k c) (splice s k t) (splice s k u) := by
  induction h with
  | @inc i t =>
    simpa only [shifted,splice_put,splice_high] using
      (Run.inc (i := k+i) (s := splice s k t))
  | @dec i t =>
    simpa only [shifted,splice_put,splice_high] using
      (Run.dec (i := k+i) (s := splice s k t))
  | seq _ _ a b => exact .seq a b
  | stop zero => exact .stop (by rw [splice_high]; exact zero)
  | again nz _ _ a b => exact .again (by rw [splice_high]; exact nz) a b

theorem compose {X : Type u} {Y : Type v} {e : X → Store} {n : Nat}
    {f g : Y → Nat} (p : X → Y) (a : Builds e n (fun x => f (p x)))
    (b : Builds (fun y _ => f y) 1 g) : Builds e n (fun x => g (p x)) := by
  intro k hk
  obtain ⟨c,runC⟩ := a k hk
  obtain ⟨d,runD⟩ := b 1 (Nat.le_refl _)
  let result := Cmd.seq c (Cmd.seq (shifted k d) (Cmd.seq (clear k) (move (k+1) k)))
  refine ⟨result,?_⟩
  intro x s ok
  obtain ⟨t,path,keep,num⟩ := runC x s ok
  let tail : Store := fun j => t (k+j)
  have tailOk : Keep 1 (fun _ => f (p x)) tail := by
    intro i hi
    have z : i = 0 := by omega
    simpa [tail,z] using num
  obtain ⟨u,run,_,answer⟩ := runD (p x) tail tailOk
  have split : splice t k tail = t := by
    funext j
    by_cases small : j < k
    · simp [splice,small]
    · simp [splice,small,tail,show k+(j-k) = j by omega]
  have next := run_shift run t k
  rw [split] at next
  let v := splice t k u
  let w := put v k 0
  have moveStep := move_run (show k+1 ≠ k by omega) w
  refine ⟨_,.seq path (.seq next (.seq (clear_run k v) moveStep)),?_,?_⟩
  · intro j hj
    have off : j ≠ k := by omega
    have off' : j ≠ k+1 := by omega
    simp [v,w,splice,put,off,off',hj,keep j hj]
  · have assign : w (k+1) = g (p x) := by
      dsimp [w,v]
      rw [away (by omega),splice_high,answer]
    simp [assign,w]

theorem unary_comp {X : Type u} {e : X → Store} {n : Nat}
    {f : X → Nat} {g : Effective.Root → Nat} (a : Builds e n f)
    (b : Builds Effective.env 1 g) : Builds e n (fun x => g ⟨f x⟩) :=
  compose (fun x => ⟨f x⟩) a b

theorem reduces {R : Problem} (sem : Sentence (TM.system p m) = Sim.single)
    (arith : SigmaOne R) :
    ∃ f, Computable f ∧ ∀ x, problem p m (f x) ↔ R x := by
  obtain ⟨Q,dec,h⟩ := arith
  obtain ⟨a,test⟩ := Sim.tag dec
  let e (x : Nat) (_ : Nat) := x
  have x : Builds e 1 id := proj (i := 0) (by decide)
  have f : Builds e 1 (fun x => pair a x) := (constant a).pair x
  have code := unary_comp f (family_build p m)
  refine ⟨_,code.machine,fun x => (family_problem p m (pair a x)).trans ?_⟩
  rw [sem]
  exact (test x 0).trans (h x).symm

end Cost.Projection.DomainCode
