import Index.Pair.Policy
import Index.Pair.Solve

/-! For a single parity condition the first player also has positional
winning choices. In the dual arena, the first move is a whole table
of directions and the second move selects an original move. -/
namespace Index.Pair.FiniteGame
open Round

variable (F : FiniteGame)

/-- The extra direction permits an empty original move type. -/
private def dual : Game where
  V := F.V
  U := F.U → F.D
  D := Option F.U
  defaultD := none
  legal := fun _ _ => True
  next := fun v f o => match o with
    | none => v
    | some u => F.next v u (f u)
  pr := fun _ v => F.pr false v + 1

/-- An absent or illegal move loses immediately for the original
first player. These are successful exits for the dual first player. -/
private def exits : F.dual.Exit where
  stop := fun v _ o => ¬ ∃ u, o = some u ∧ F.legal v u = true
  ok := fun _ _ _ => True

private def limit : Nat := (0 :: F.vertices.elems.map (F.pr false)).max (by simp)

private theorem le_limit (a : F.V) : F.pr false a ≤ F.limit :=
  List.le_max_of_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,F.vertices.covers _,rfl⟩))

private theorem solve_dual : F.dual.Solved F.exits := by
  apply F.dual.solved F.exits (fun _ => F.limit+2)
  intro v _ _ _ _ _
  change F.pr false v + 1 < F.limit+2
  have := F.le_limit v
  omega

private theorem opposite {p : Nat → Nat} (h : MaxEven p) :
    ¬ MaxEven (fun i => p i + 1) := by
  obtain ⟨e,even,freq,n,bound⟩ := h
  rintro ⟨f,even',freq',m,bound'⟩
  obtain ⟨i,hi,eq⟩ := freq m
  obtain ⟨j,hj,eq'⟩ := freq' n
  have upper := bound' i hi
  have lower := bound j hj
  dsimp only at upper eq'
  omega

private theorem even_of_not_odd {p : Nat → Nat} (bound : ∀ n, p n ≤ F.limit)
    (no : ¬ MaxEven (fun n => p n + 1)) : MaxEven p := by
  obtain ⟨e,⟨N,top⟩,least⟩ := least_nat
    (p := fun e => ∃ N, ∀ n ≥ N, p n ≤ e) ⟨F.limit,0,fun n _ => bound n⟩
  have freq : ∀ n, ∃ i ≥ n, p i = e := by
    intro n
    apply Classical.byContradiction
    intro absent
    have ne (i : Nat) (hi : max n N ≤ i) : p i ≠ e :=
      fun eq => absent ⟨i,by omega,eq⟩
    have small (i : Nat) (hi : max n N ≤ i) : p i < e :=
      Nat.lt_of_le_of_ne (top i (by omega)) (ne i hi)
    have := small _ (Nat.le_refl _)
    have := least (e-1) ⟨max n N,fun i hi => by have := small i hi; omega⟩
    omega
  refine ⟨e,?_,freq,N,top⟩
  by_cases even : e % 2 = 0
  · exact even
  apply False.elim
  apply no
  refine ⟨e+1,by omega,?_,N,fun n hn => Nat.succ_le_succ (top n hn)⟩
  intro n
  obtain ⟨i,hi,eq⟩ := freq n
  exact ⟨i,hi,congrArg Nat.succ eq⟩

private theorem original_fair (same : ∀ v, F.pr false v = F.pr true v)
    (a : Nat → F.V) (no : ¬ F.dual.fair a) : F.game.fair a := by
  have one : MaxEven (fun n => F.pr false (a n)) := by
    apply F.even_of_not_odd (fun n => F.le_limit _)
    exact fun h => no fun _ => h
  intro i
  change MaxEven (fun n => F.pr i (a n))
  cases i
  · exact one
  · simp only [← same]
    exact one

/-- Pair the two plans, always consulting the table at the actual
original move. No exceptional exit is possible on this play. -/
private theorem not_dual (v : F.V) (win : F.game.win F.game.ongoing v) :
    ¬ F.dual.win F.exits v := by
  obtain ⟨P,s,hs⟩ := win
  rintro ⟨Q,t,ht⟩
  let step (z : P.S × Q.S) : P.S × Q.S :=
    (P.update z.1 (Q.play z.2 (P.play z.1)), Q.update z.2 (some (P.play z.1)))
  let z := Nat.rec (motive := fun _ => P.S × Q.S) (s,t) (fun _ x => step x)
  let a := fun n => (z n).1
  let b := fun n => (z n).2
  let u := fun n => P.play (a n)
  let d := fun n => Q.play (b n) (u n)
  have no (n : Nat) (eq : P.pos (a n) = Q.pos (b n)) :
      ¬F.exits.stop (Q.pos (b n)) (Q.play (b n)) (some (u n)) := by
    intro bad
    exact bad ⟨u n,rfl,eq ▸ P.legal (a n)⟩
  have eq (n : Nat) : P.pos (a n) = Q.pos (b n) := by
    induction n with
    | zero => exact hs.trans ht.symm
    | succ n ih =>
      have l := P.step (a n) (d n) (fun h => h)
      have r := Q.step (b n) (some (u n)) (no n ih)
      change P.pos (a (n+1)) = F.next (P.pos (a n)) (u n) (d n) at l
      change Q.pos (b (n+1)) = F.next (Q.pos (b n)) (u n) (d n) at r
      rw [ih] at l
      exact l.trans r.symm
  have yes := P.inf a d (fun _ h => h) (fun _ => rfl) false
  have bad := Q.inf b (fun n => some (u n)) (fun n => no n (eq n)) (fun _ => rfl) false
  have coincide : (fun n => P.pos (a n)) = (fun n => Q.pos (b n)) := funext eq
  change MaxEven (fun n => F.pr false ((fun m => P.pos (a m)) n)) at yes
  rw [coincide] at yes
  exact opposite yes bad

private abbrev Live (a : F.V) := ¬ F.dual.win F.exits a
private abbrev ReplyPlan := F.dual.Defense F.exits F.Live

private theorem answered (R : F.ReplyPlan) (a : F.V) (ha : F.Live a)
    (f : F.U → F.D) : ∃ u, R.reply a f = some u ∧ F.legal a u = true := by
  apply Classical.byContradiction
  intro bad
  exact R.done a f ha trivial bad trivial

/-- Some legal move is selected on tables realizing every possible
direction at this move. Otherwise choose one missing direction per
move and use those directions as a single table. -/
private theorem diagonal (R : F.ReplyPlan) (a : F.V) (ha : F.Live a) :
    ∃ u, F.legal a u = true ∧
      ∀ d : F.D, ∃ f : F.U → F.D, R.reply a f = some u ∧ f u = d := by
  apply Classical.byContradiction
  intro bad
  have miss (u : F.U) : ∃ d : F.D, F.legal a u = true →
      ∀ f : F.U → F.D, R.reply a f = some u → f u ≠ d := by
    by_cases ok : F.legal a u = true
    · have h : ¬ ∀ d : F.D, ∃ f : F.U → F.D, R.reply a f = some u ∧ f u = d :=
        fun all => bad ⟨u,ok,all⟩
      simp only [Classical.not_forall] at h
      obtain ⟨d,no⟩ := h
      exact ⟨d,fun _ f eq dir => no ⟨f,eq,dir⟩⟩
    · exact ⟨F.defaultD,fun h => False.elim (ok h)⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice miss
  obtain ⟨u,eq,ok⟩ := F.answered R a ha f
  exact hf u ok f eq rfl

/-- Positional winning choices for the first player when both tests
read the same priority map. The uniform dual defense works on every
live vertex, so the choices need no history. -/
theorem policy (same : ∀ v, F.pr false v = F.pr true v) (v : F.V)
    (win : F.game.win F.game.ongoing v) : Nonempty (F.Policy v) := by
  obtain ⟨R⟩ := F.solve_dual
  let pick (a : F.V) (ha : F.Live a) := (F.diagonal R a ha).choose
  have ok (a : F.V) (ha : F.Live a) : F.legal a (pick a ha) = true :=
    (F.diagonal R a ha).choose_spec.1
  have table (a : F.V) (ha : F.Live a) (d : F.D) :
      ∃ f : F.U → F.D, R.reply a f = some (pick a ha) ∧ f (pick a ha) = d :=
    (F.diagonal R a ha).choose_spec.2 d
  have avoid (a : F.V) (ha : F.Live a) (f : F.U → F.D) :
      ¬ F.exits.stop a f (R.reply a f) := fun bad => R.done a f ha trivial bad trivial
  have step (a : F.V) (ha : F.Live a) (d : F.D) (f : F.U → F.D)
      (resp : R.reply a f = some (pick a ha) ∧ f (pick a ha) = d) :
      F.dual.next a f (R.reply a f) = F.next a (pick a ha) d := by
    rw [resp.1, ← resp.2]
    rfl
  refine ⟨⟨F.Live, F.not_dual v win, pick, ok, ?_, ?_⟩⟩
  · intro a ha d
    obtain ⟨f,hf⟩ := table a ha d
    rw [← step a ha d f hf]
    exact R.step a f ha trivial (avoid a ha f)
  · intro a h d path
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (fun i => table (a i) (h i) (d i))
    apply F.original_fair same a
    apply R.inf a f (h 0) (fun _ => trivial) (fun i => avoid _ (h i) (f i))
    intro i
    exact (path i).trans (step _ (h i) _ _ (hf i)).symm

end Index.Pair.FiniteGame
