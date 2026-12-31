import Index.Limit.Threshold

/-! A finite defense bounds each active S counter on every legal
prefix on which the B cap is respected. The graph used for pumping
stores the actual B valuations as well as the defense state. -/
namespace Index.Limit.Task
open Factor

variable {F : Task} {x : F.V} (H : F.arena.Adam (F.beginAt x))

namespace Defense

abbrev Cell (b : Nat) := H.S × F.State × (Fin F.nb → Fin (b+1))

def cells (b : Nat) : Listing (Cell H b) :=
  H.states.prod (F.vertices'.prod (.arr _ (.fin _)))

def cap (b : Nat) := (cells H b).elems.length

variable {b : Nat}
def dir (q : Cell H b) (u : F.U) : F.Response := H.reply q.1 q.2.1 u

def valid (q : Cell H b) (u : F.U) (q' : Cell H b) :=
  F.can q.2.1 u = true ∧ q'.1 = H.update q.1 q.2.1 u ∧
  q'.2.1 = F.move q.2.1 u (dir H q u) ∧
  ∀ c, (q'.2.2 c).val = (F.bop q.2.1.1 u (dir H q u).1 c).apply (q.2.2 c).val

def charge (c : Fin F.ns) (q : Cell H b) (u : F.U) :=
  activeOp (F.sop q.2.1.1 u (dir H q u).1 c) (q.2.1.2 c)

theorem quiet (q : Nat → Cell H b) (u : Nat → F.U)
    (start : (q 0).1 = H.start) (init : (q 0).2.1 = F.beginAt x)
    (zero : ∀ c, ((q 0).2.2 c).val = 0)
    (path : ∀ i, valid H (q i) (u i) (q (i+1))) (c : Fin F.ns) :
    Quiet (fun i => charge H c (q i) (u i)) := by
  apply Classical.byContradiction
  intro loud
  apply H.unfair (fun i => (q i).1) (fun i => (q i).2.1) u start init
    (fun i => (path i).1) (fun i => (path i).2.1) (fun i => (path i).2.2.1)
  apply (F.accept_iff _ _ _).mpr
  refine ⟨?_,fun silent => False.elim (loud (silent c))⟩
  intro a
  let op (i : Nat) := F.bop (q i).2.1.1 (u i) (dir H (q i) (u i)).1 a
  have eq (n) : bCount op n = ((q n).2.2 a).val := by
    induction n with
    | zero => exact (zero a).symm
    | succ i ih =>
      rw [bCount,ih]
      exact ((path i).2.2.2 a).symm
  exact quiet_of_bound (b := b) (op := op) fun i => (eq i).symm ▸
    (Nat.le_of_lt_succ ((q i).2.2 a).isLt)

theorem active_bound
    (s : Nat → H.S) (v : Nat → F.State) (u : Nat → F.U) (d : Nat → F.Response)
    (start : s 0 = H.start) (init : v 0 = F.beginAt x)
    (ans : ∀ i, d i = H.reply (s i) (v i) (u i))
    (memory : ∀ i, s (i+1) = H.update (s i) (v i) (u i))
    (step : ∀ i, v (i+1) = F.move (v i) (u i) (d i))
    (bounded : ∀ a n, bCount (fun i => F.bop (v i).1 (u i) (d i).1 a) n ≤ b)
    (N : Nat) (path : ∀ i, i < N → F.can (v i) (u i) = true)
    (c : Fin F.ns) (on : (v N).2 c = true) :
    sCount (fun i => F.sop (v i).1 (u i) (d i).1 c) N ≤ cap H b := by
  let q : Nat → Cell H b := fun i =>
    (s i,v i,fun a => ⟨_,Nat.lt_succ_of_le (bounded a i)⟩)
  have same (i) : dir H (q i) (u i) = d i := (ans i).symm
  have edge (i) (hi : i < N) : valid H (q i) (u i) (q (i+1)) := by
    unfold valid
    rw [same]
    exact ⟨path i hi,memory i,step i,fun _ => rfl⟩
  have pumped := pump_bound (cells H b) (valid H) (charge H c) q u N edge (by
    intro w y h0 h
    apply quiet H w y _ _ _ h
    · rw [h0]; exact start
    · rw [h0]; exact init
    · rw [h0]; exact fun _ => rfl)
  let op (i) := F.sop (v i).1 (u i) (d i).1 c
  have live (i) : (v (i+1)).2 c = track (op i) ((v i).2 c) ((d i).2 c) := by
    rw [step]
    rfl
  have eq : (fun i => charge H c (q i) (u i)) =
      (fun i => activeOp (op i) ((v i).2 c)) := by
    funext i
    unfold charge
    rw [same]
  rw [eq,active_value (on := fun i => (v i).2 c) (mask := fun i => (d i).2 c)
    live N on] at pumped
  exact pumped

/-- A check in either possible direction sees the same preceding
counter history, even if the defense chooses the other direction. -/
theorem either_dir {k : Nat} {t : Addr → F.V} {f : Addr → F.U}
    (pass : ∀ δ : Word.Ray, F.Pass (fun i => t (Odd.pref δ i))
      (fun i => f (Odd.pref δ i)) δ b k)
    (δ : Word.Ray) (n : Nat) (d : Bool) (c : Fin F.ns)
    (check : F.sop (t (Odd.pref δ n)) (f (Odd.pref δ n)) d c = .checkReset) :
    k < sCount (fun i => F.sop (t (Odd.pref δ i)) (f (Odd.pref δ i)) (δ i) c) n := by
  let η (i : Nat) := if i < n then δ i else d
  have same (i) (hi : i ≤ n) : Odd.pref η i = Odd.pref δ i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Odd.pref_succ, Odd.pref_succ,ih (by omega),show η i = δ i by exact ite_eq_left (show i < n from hi)]
  let op (β : Word.Ray) (i : Nat) := F.sop (t (Odd.pref β i)) (f (Odd.pref β i)) (β i) c
  have eq (i) (hi : i ≤ n) : sCount (op η) i = sCount (op δ) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e : op η i = op δ i := by
        unfold op
        rw [same _ (by omega),show η i = δ i by exact ite_eq_left (show i < n from hi)]
      rw [sCount,sCount,e,ih (by omega)]
  change k < sCount (op δ) n
  rw [← eq _ (Nat.le_refl n)]
  apply (pass η).2.2.1 c n
  dsimp only
  rw [same _ (Nat.le_refl n),show η n = d by simp [η]]
  exact check

/-- Play the defense against an alleged tree even before legality of
its checks in the qualitative arena has been established. -/
structure Walk (t : Addr → F.V) (f : Addr → F.U) where
  s : Nat → H.S
  v : Nat → F.State
  d : Nat → F.Response
  start : s 0 = H.start
  init : v 0 = F.beginAt x
  label : ∀ i, (v i).1 = t (Odd.pref (fun n => (d n).1) i)
  reply : ∀ i, d i = H.reply (s i) (v i) (f (Odd.pref (fun n => (d n).1) i))
  memory : ∀ i, s (i+1) = H.update (s i) (v i) (f (Odd.pref (fun n => (d n).1) i))
  step : ∀ i, v (i+1) = F.move (v i) (f (Odd.pref (fun n => (d n).1) i)) (d i)

def walk {t : Addr → F.V} {f : Addr → F.U} (init : t [] = x)
    (child : ∀ a d, t (a++[d]) = F.next (t a) (f a) d) : Walk H t f := by
  let Z := Addr × H.S × F.State
  let act (z : Z) := H.reply z.2.1 z.2.2 (f z.1)
  let succ (z : Z) : Z :=
    (z.1++[(act z).1], H.update z.2.1 z.2.2 (f z.1), F.move z.2.2 (f z.1) (act z))
  let a (n : Nat) : Z := Nat.rec ([],H.start,F.beginAt x) (fun _ z => succ z) n
  let d (n : Nat) := act (a n)
  have addr (i) : Odd.pref (fun n => (d n).1) i = (a i).1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Odd.pref_succ,ih]
  refine ⟨fun i => (a i).2.1,fun i => (a i).2.2,d,rfl,rfl,?_,?_,?_,?_⟩
  · intro i
    rw [addr]
    induction i with
    | zero => exact init.symm
    | succ i ih =>
      change F.next (a i).2.2.1 (f (a i).1) (d i).1 = t ((a i).1++[(d i).1])
      rw [child,ih]
  all_goals
    intro i
    rw [addr]

end Defense

open Defense

theorem of_adam (b k : Nat) (big : cap H b ≤ k) : ¬ F.Witness x b k := by
  rintro ⟨t,f,init,legal,child,pass⟩
  let W := walk H init child
  let δ : Word.Ray := fun n => (W.d n).1
  let u (i : Nat) := f (Odd.pref δ i)
  have bound : ∀ a n, bCount (fun i => F.bop (W.v i).1 (u i) (W.d i).1 a) n ≤ b := by
    simp only [W.label]
    exact (pass δ).2.2.2
  have ok (i) : F.can (W.v i) (u i) = true := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      apply F.can_iff.mpr
      refine ⟨by rw [W.label]; exact legal _,?_⟩
      intro d c check
      rw [W.label] at check
      cases on : (W.v i).2 c with
      | false => rfl
      | true =>
        have high := either_dir pass δ i d c check
        have small := active_bound H W.s W.v u W.d W.start W.init W.reply W.memory W.step
          bound i ih c on
        simp only [W.label] at small
        exact False.elim (Nat.not_le_of_lt high (Nat.le_trans small big))
  have reply : W.d = fun i => H.reply (W.s i) (W.v i) (u i) := funext W.reply
  apply H.unfair W.s W.v u W.start W.init ok W.memory
  · intro i
    exact (W.step i).trans (congrArg (F.move (W.v i) (u i)) (W.reply i))
  · rw [← reply]
    apply (F.accept_iff _ _ _).mpr
    refine ⟨fun c => quiet_of_bound (bound c), fun _ => ?_⟩
    simp only [W.label]
    exact ⟨(pass δ).1,(pass δ).2.1⟩

end Index.Limit.Task
