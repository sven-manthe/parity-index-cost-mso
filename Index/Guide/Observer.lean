import Index.Guide.ObserverSpec
import Index.Sharp.Word

/-! A deterministic parity observer for complement, obtained by running
the cascade with counters saturated at one beyond the threshold.
With no input counters every finite B cap means the same language. -/

namespace Index.Guide
open Sharp
open Sharp.Engine

namespace Saturated

variable {X : Type} {A : Alg X}

def regEq (A : Alg X) : (r : Nat) → DecidableEq (cascade A r).C
  | 0 => inferInstanceAs (DecidableEq Unit)
  | r+1 =>
    letI := regEq A r
    inferInstanceAs (DecidableEq (Sum (Layer.Key A) (cascade A r).C))

def Threshold (D : Trans X) : Prop :=
  ∀ k q y v w, (∀ c, k < v c ↔ k < w c) → D.greedy k q y v = D.greedy k q y w

theorem layer_threshold (D : Engine A) (r : Nat) (ih : Threshold D.toTrans) :
    Threshold (D.layer r).toTrans := by
  intro k q y v w h
  have eq : Layer.press A k (fun c => v (.inl c)) =
      Layer.press A k (fun c => w (.inl c)) := by
    funext c
    exact decide_eq_decide.mpr (h (.inl c))
  change D.select r k q y v = D.select r k q y w
  unfold select
  dsimp only
  rw [eq]
  exact congrArg (Prod.mk _) (ih _ _ _ _ _ (fun c => h (.inr c)))

theorem cascade_threshold (A : Alg X) (r : Nat) : Threshold (cascade A r).toTrans := by
  induction r with
  | zero => intro k q y v w h; rfl
  | succ r ih => exact layer_threshold _ _ ih

variable {l : Nat} (D : Trans (Fin l)) (k : Nat)

abbrev State := D.Q × (D.C → Fin (k+2))

def sat (n : Nat) : Fin (k+2) := ⟨min n (k+1),by omega⟩

theorem sat_advance (n : Nat) (op : SOp) :
    sat k (advance op (sat k n).val) = sat k (advance op n) := by
  apply Fin.ext
  cases op <;> simp only [advance,sat] <;> omega

def move (a : State D k) (x : Fin l) := D.greedy k a.1 x (fun c => (a.2 c).val)

def make [DecidableEq D.C] : Observer l :=
  letI := D.eqQ
  letI := D.counters.decFunc (Y := Fin (k+2))
  { Q := State D k
    states := ⟨fun _ => D.states.prod (D.counters.func (.fin _))⟩
    eq := inferInstance
    start := (D.start, fun _ => sat k 0)
    step := fun a x =>
      let t := D.step a.1 x (move D k a x)
      (t.1,fun c => sat k (advance (t.2.2 c) (a.2 c).val))
    priority := fun a x => (D.step a.1 x (move D k a x)).2.1 }


theorem trace [DecidableEq D.C] (threshold : Threshold D) (s : Nat → Fin l) :
    ∃ u q v, D.Trace s u q v (fun i => (make D k).priority ((make D k).state s i) (s i)) ∧
      ∀ i, u i = D.greedy k (q i) (s i) (v i) := by
  let a : Nat → State D k := (make D k).state s
  let q := fun i => (a i).1
  let u := fun i => move D k (a i) (s i)
  let cmd := fun i c => (D.step (q i) (s i) (u i)).2.2 c
  let v := fun i c => sCount (fun j => cmd j c) i
  have count (i c) : v (i+1) c = advance (cmd i c) (v i c) :=
    Trans.sCount_step (fun j => cmd j c) i
  have sim (i c) : (a i).2 c = sat k (v i c) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change sat k (advance (cmd i c) ((a i).2 c).val) = sat k (v (i+1) c)
      rw [ih,count,sat_advance]
  refine ⟨u,q,v,⟨rfl,fun _ => rfl,fun _ => rfl,count,fun _ => rfl⟩,?_⟩
  intro i
  apply threshold
  intro c
  rw [sim]
  simp only [sat]
  omega

end Saturated

variable {l : Nat}

def observer (T : WordTable l) : Observer l :=
  let M := model T
  letI : DecidableEq M.machine.C := Saturated.regEq M.alg M.alg.elts.elems.length
  Saturated.make M.machine (M.bound 0)

theorem observer_iff (T : WordTable l) (zero : T.counters = 0) (s : Nat → Fin l) :
    MaxEven (fun i => (observer T).priority ((observer T).state s i) (s i)) ↔
      ¬T.machine.low s 0 := by
  let M := model T
  let D := cascade M.alg M.alg.elts.elems.length
  letI : DecidableEq M.machine.C := Saturated.regEq M.alg M.alg.elts.elems.length
  have threshold : Saturated.Threshold M.machine :=
    fun k q y => Saturated.cascade_threshold M.alg _ k q (M.alg.letter y)
  obtain ⟨u,q,v,tr,greedy⟩ := Saturated.trace M.machine (M.bound 0) threshold s
  constructor
  · intro par low
    obtain ⟨C⟩ := M.cheap low
    have checks : M.machine.Checks s u q v (M.bound 0) := by
      intro i c
      rw [greedy]
      exact D.safe (M.bound 0) _ _ _ c
    exact D.outcome (cascade_correct (.cheap C) _ _) C.letter tr checks par
  · intro no
    let R := M.real s
    have out := D.outcome (cascade_correct (.real R : Mode M.alg (M.bound 0)) _ _)
      R.letter tr greedy
    unfold Mode.Outcome at out
    rcases out with par|⟨_,_,run,init,legal,even,_⟩
    · exact par
    apply False.elim
    apply no
    refine ⟨run,init,legal,even,?_⟩
    intro c
    have : c.val < T.counters := c.isLt
    omega

def determinizer : Determinizer where
  make := observer
  correct := observer_iff

end Index.Guide
