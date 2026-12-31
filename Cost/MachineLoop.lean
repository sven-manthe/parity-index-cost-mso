import Cost.MachineBuilds

/-! An unbounded search around a total stage test. The loop guard is
tape 3. Each body computes the negated answer and increments the
stage on tape 2. On divergence every reachable configuration can
still reach a nonblank loop entry. -/
namespace Cost.Machine.Sim
open Pilot


def start (x j : Nat) : Store :=
  fun i => if i = 0 then x else if i = 1 then j else 0

def testEnv (a : Nat × Nat × Nat) : Store :=
  arguments a.1 a.2.1 a.2.2

structure Stage (x j t : Nat) (s : Store) : Prop where
  first : s 0 = x
  second : s 1 = j
  time : s 2 = t
  ready : s 3 = 1

/-- The arithmetic compiler can leave arbitrary scratch data above
register 3. The next iteration works from every such store. -/
def Body (c : Cmd) :=
  ∀ x j t s, Stage x j t s → ∃ u,
    Run c s u ∧ u 0 = x ∧ u 1 = j ∧ u 2 = t+1 ∧ u 3 = (!found x j t).toNat

theorem body_exists : ∃ c, Body c := by
  have x : Builds testEnv 3 (fun a => a.1) :=
    (proj (i := 0) (by decide)).congr (by intro; rfl)
  have j : Builds testEnv 3 (fun a => a.2.1) :=
    (proj (i := 1) (by decide)).congr (by intro; rfl)
  have t : Builds testEnv 3 (fun a => a.2.2) :=
    (proj (i := 2) (by decide)).congr (by intro; rfl)
  obtain ⟨c,ok⟩ := (found_build x j t).neg 3 (Nat.le_refl _)
  refine ⟨c ;; .inc 2,fun x j t s h => ?_⟩
  have matchEnv : Keep 3 (testEnv (x,j,t)) s := by
    intro i hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.second
    | 2 => exact h.time
    | _+3 => omega
  obtain ⟨u,run,keep,ans⟩ := ok _ s matchEnv
  refine ⟨_,.seq run .inc,?_,?_,?_,?_⟩
  · exact (away (by decide : 0 ≠ 2)).trans ((keep 0 (by decide)).trans h.first)
  · exact (away (by decide : 1 ≠ 2)).trans ((keep 1 (by decide)).trans h.second)
  · rw [here,keep 2 (by decide),h.time]
  · exact (away (by decide : 3 ≠ 2)).trans ans

def header (c : Cmd) : List Pilot.Op :=
  [.left 3,.mark 3,.onBlank 3 (4+size c)]

def machine (c : Cmd) : List Pilot.Op :=
  header c ++ code 3 c ++ [.goto 2]

variable {m : Nat} {c : Cmd} {x j t : Nat} {s u : Store}

theorem init_loop (hm : 3 < m) (c : Cmd) (x j : Nat) :
    Reaches (machine c) (0,encode m (start x j))
      (2,encode m (put (start x j) 3 1)) := by
  have inc : Run (.inc 3) (start x j) (put (start x j) 3 1) := .inc
  exact compiled inc m hm []
    (.onBlank 3 (4+size c) :: (code 3 c ++ [.goto 2]))

theorem open_loop (hm : 3 < m) (c : Cmd) (hs : s 3 = 1) :
    step (machine c) (2,encode m s) = some (3,encode m s) := by
  simp [machine,header,step,Pilot.Op.act,hm,encode,Pilot.unary,hs]

theorem close_loop (hm : 3 < m) (c : Cmd) (hs : s 3 = 0) :
    step (machine c) (2,encode m s) = some ((machine c).length,encode m s) := by
  simp [machine,header,step,Pilot.Op.act,hm,encode,Pilot.unary,hs]
  omega

theorem back (fit : width c ≤ m) (run : Run c s u) :
    Reaches (machine c) (3,encode m s) (2,encode m u) := by
  have body := compiled run m fit (header c) [.goto 2]
  have jump := one (header c ++ code 3 c) (.goto 2) [] (encode m u)
  rw [List.length_append,code_len] at jump
  exact body.trans jump

def Entry (m x j t : Nat) (z : Nat × Bank m) :=
  ∃ s, Stage x j t s ∧ z = (2,encode m s)

theorem enter (m x j : Nat) : Entry m x j 0 (2,encode m (put (start x j) 3 1)) :=
  ⟨_,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

theorem resume (hm : 3 < m) (fit : width c ≤ m) (body : Body c)
    {z : Nat × Bank m} (entry : Entry m x j t z) (fail : found x j t = false) :
    ∃ a b, step (machine c) z = some a ∧ Reaches (machine c) a b ∧ Entry m x j (t+1) b := by
  obtain ⟨s,h,rfl⟩ := entry
  obtain ⟨u,run,i,k,time,ans⟩ := body x j t s h
  rw [fail] at ans
  exact ⟨_,_,open_loop hm c h.ready,back fit run,⟨u,⟨i,k,time,ans⟩,rfl⟩⟩

theorem finish (hm : 3 < m) (fit : width c ≤ m) (body : Body c)
    {z : Nat × Bank m} (entry : Entry m x j t z) (ok : found x j t = true) :
    ∃ a, Reaches (machine c) z a ∧ step (machine c) a = none := by
  obtain ⟨s,h,rfl⟩ := entry
  obtain ⟨u,run,_,_,_,ans⟩ := body x j t s h
  rw [ok] at ans
  exact ⟨_,.cons (open_loop hm c h.ready)
    ((back fit run).trans (.cons (close_loop hm c ans) .refl)),by simp [step]⟩

/-- A successful stage need not be the first. Either an earlier test
already exits or the loop reaches this stage. -/
theorem reaches_halt (hm : 3 < m) (fit : width c ≤ m) (body : Body c)
    (ok : found x j t = true) :
    ∃ a, Reaches (machine c) (0,encode m (start x j)) a ∧ step (machine c) a = none := by
  have work (d i : Nat) (eq : i+d = t) (z : Nat × Bank m) (entry : Entry m x j i z) :
      ∃ a, Reaches (machine c) z a ∧ step (machine c) a = none := by
    induction d generalizing i z with
    | zero =>
      have : i = t := by omega
      exact finish hm fit body entry (this.symm ▸ ok)
    | succ d ih =>
      cases test : found x j i with
      | true => exact finish hm fit body entry test
      | false =>
        obtain ⟨a,b,stepEq,path,next⟩ := resume hm fit body entry test
        obtain ⟨z',reach,stop⟩ := ih (i+1) (by omega) b next
        exact ⟨_,.cons stepEq (path.trans reach),stop⟩
  obtain ⟨z,path,stop⟩ := work t 0 (by omega) _ (enter m x j)
  exact ⟨z,(init_loop hm c x j).trans path,stop⟩

/-- No spurious termination can arise inside one compiled test.
Every reachable state retains a path to a nonblank loop entry. -/
theorem no_halt (hm : 3 < m) (fit : width c ≤ m) (body : Body c)
    (fail : ∀ t, found x j t = false) {a : Nat × Bank m}
    (path : Reaches (machine c) (0,encode m (start x j)) a) :
    step (machine c) a ≠ none := by
  let P (z : Nat × Bank m) := ∃ i b, Reaches (machine c) z b ∧ Entry m x j i b
  have more (z) (h : P z) : ∃ w, step (machine c) z = some w ∧ P w := by
    obtain ⟨i,b,reach,entry⟩ := h
    cases reach with
    | refl =>
      obtain ⟨u,v,eq,r,e⟩ := resume hm fit body entry (fail i)
      exact ⟨u,eq,i+1,v,r,e⟩
    | cons h r => exact ⟨_,h,i,b,r,entry⟩
  have preserve (z w) (reach : Reaches (machine c) z w) (h : P z) : P w := by
    induction reach with
    | refl => exact h
    | cons eq _ ih =>
      obtain ⟨v,e,hv⟩ := more _ h
      cases Option.some.inj (e.symm.trans eq)
      exact ih hv
  obtain ⟨_,e,_⟩ := more a (preserve _ _ path ⟨0,_,init_loop hm c x j,enter ..⟩)
  rw [e]
  simp

theorem loop_iff (hm : 3 < m) (fit : width c ≤ m) (body : Body c) (x j : Nat) :
    (∃ z, Reaches (machine c) (0,encode m (start x j)) z ∧ step (machine c) z = none) ↔
      ∃ t, found x j t = true := by
  constructor
  · rintro ⟨z,path,stop⟩
    apply Classical.byContradiction
    intro never
    have fail : ∀ t, found x j t = false := by simpa using never
    exact no_halt hm fit body fail path stop
  · rintro ⟨t,ok⟩
    exact reaches_halt hm fit body ok

end Cost.Machine.Sim
