import Index.Guide.Spec
import Index.Pair.Game

/-! Obtain positional rows from defense in a game on a pair of runs.
The first component may be a fixed labelled tree, with addresses as
states and constant priority zero. This uses exactly the same argument
as the product with an arbitrary finite automaton. -/
namespace Index.Guide
open Factor

variable {l : Nat}

namespace Joint

def cap (A : Aut l) : Nat :=
  (0 :: (List.finRange _).map A.priority).max (by simp) + 1

theorem priority_lt (A : Aut l) (q : A.Q) : A.priority q < cap A :=
  Nat.lt_succ_of_le (List.le_max_of_mem (by simp))

structure Source (l : Nat) where
  Q : Type
  initial : Q → Prop
  delta : Fin l → Q → Q → Q → Prop
  priority : Q → Nat
  bound : Nat
  bounded : ∀ q, priority q < bound

namespace Source
variable (B : Source l) (Y : Aut l)

structure Run (t : InputTree l) (β : Addr → B.Q) : Prop where
  root : B.initial (β [])
  step : ∀ u, B.delta (t u) (β u) (β (u++[false])) (β (u++[true]))
  parity : ∀ δ : Word.Ray, MaxEven (fun i => B.priority (β (Odd.pref δ i)))

def game : Index.Pair.Game where
  V := B.Q × Y.Q
  U := Fin l × (B.Q × Y.Q) × (B.Q × Y.Q)
  D := Bool
  defaultD := false
  legal v u := B.delta u.1 v.1 u.2.1.1 u.2.2.1 ∧
    Y.delta u.1 v.2 u.2.1.2 u.2.2.2
  next _ u d := if d then u.2.2 else u.2.1
  pr i v := if i then Y.priority v.2 else B.priority v.1

theorem game_bounded : (B.game Y).bounded (B.game Y).ongoing
    (fun i => if i then cap Y else B.bound) := by
  intro v _ _ _ _ i
  cases i
  · exact B.bounded _
  · exact priority_lt _ _

/-- An arbitrary winning plan unfolds simultaneously on both branches,
preserving the whole chosen transition and the common input letter. -/
theorem witness (v : B.Q × Y.Q) (first : B.initial v.1) (second : Y.initial v.2)
    (win : (B.game Y).win (B.game Y).ongoing v) :
    ∃ t β, B.Run t β ∧ Y.accepts t := by
  obtain ⟨P, start, init⟩ := win
  let node (u : Addr) := u.foldl (fun x (b : Bool) => P.update x b) start
  let pair (u : Addr) : B.Q × Y.Q := P.pos (node u)
  let play (u : Addr) : Fin l × (B.Q × Y.Q) × (B.Q × Y.Q) := P.play (node u)
  let t (u : Addr) := (play u).1
  let β (u : Addr) := (pair u).1
  let α (u : Addr) := (pair u).2
  have left (u : Addr) : pair (u++[false]) = (play u).2.1 := by
    have h := P.step (node u) false (fun bad => bad)
    unfold pair node
    rw [List.foldl_append]
    exact h
  have right (u : Addr) : pair (u++[true]) = (play u).2.2 := by
    have h := P.step (node u) true (fun bad => bad)
    unfold pair node
    rw [List.foldl_append]
    exact h
  have both (u : Addr) :
      B.delta (t u) (β u) (β (u++[false])) (β (u++[true])) ∧
        Y.delta (t u) (α u) (α (u++[false])) (α (u++[true])) := by
    unfold β α
    rw [left,right]
    exact P.legal (node u)
  have fair (δ : Word.Ray) : (B.game Y).fair (fun n => pair (Odd.pref δ n)) := by
    apply P.inf (fun n => node (Odd.pref δ n)) δ (fun _ bad => bad)
    intro n
    simp [Odd.pref_succ, node, List.foldl_append]
  have atRoot : pair [] = v := init
  refine ⟨t, β, ⟨?_,fun u => (both u).1,fun δ => fair δ false⟩,
    α, ⟨?_,fun u => (both u).2⟩,fun δ => fair δ true⟩
  · unfold β
    rw [atRoot]
    exact first
  · unfold α
    rw [atRoot]
    exact second

/-- A common defense for all losing positions supplies one row per
first-component transition. A bad branch through such rows would be
a fair play against that defense. -/
theorem avoid (solved : (B.game Y).Solved (B.game Y).ongoing)
    (disjoint : ∀ t β, B.Run t β → ¬Y.accepts t) :
    ∃ g : B.Q → Fin l → B.Q → B.Q → Row Y, ∀ t β, B.Run t β →
      ¬ Bad Y t (fun u => g (β u) (t u) (β (u++[false])) (β (u++[true]))) := by
  obtain ⟨D⟩ := solved
  refine ⟨fun b a x y q j k => D.reply (b,q) (a,(x,j),(y,k)), ?_⟩
  rintro t β run ⟨δ,q,init,trans,par⟩
  let path (i : Nat) := Odd.pref δ i
  let v (i : Nat) : B.Q × Y.Q := (β (path i),q i)
  have lost : ¬ (B.game Y).win (B.game Y).ongoing (v 0) := by
    intro win
    obtain ⟨s,γ,good,acc⟩ := B.witness Y (v 0) run.root init win
    exact disjoint s γ good acc
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice trans
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice ha
  let u (i : Nat) : Fin l × (B.Q × Y.Q) × (B.Q × Y.Q) :=
    (t (path i), (β (path i++[false]),a i), (β (path i++[true]),b i))
  have legal (i : Nat) : (B.game Y).legal (v i) (u i) :=
    ⟨run.step _,(hb i).1⟩
  have next (i : Nat) : v (i+1) = (B.game Y).next (v i) (u i) (D.reply (v i) (u i)) := by
    have dir : D.reply (v i) (u i) = δ i := (hb i).2.1
    rw [dir]
    change (β (Odd.pref δ (i+1)), q (i+1)) =
      if δ i then (β (path i++[true]),b i) else (β (path i++[false]),a i)
    rw [Odd.pref_succ, ← (hb i).2.2]
    cases δ i <;> rfl
  apply D.inf v u lost legal (fun _ bad => bad) next
  intro i
  cases i
  · exact run.parity δ
  · exact par

end Source

def fixed (t : InputTree l) : Source l where
  Q := Addr
  initial u := u = []
  delta a u x y := a = t u ∧ x = u++[false] ∧ y = u++[true]
  priority _ := 0
  bound := 1
  bounded _ := Nat.zero_lt_succ _

theorem fixed_run (t : InputTree l) : (fixed t).Run t (fun u => u) :=
  ⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩,
    fun _ => ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩⟩

theorem fixed_unique {t s : InputTree l} {β : Addr → Addr} (h : (fixed t).Run s β) :
    s = t := by
  have node (u : Addr) : β u.reverse = u.reverse := by
    induction u with
    | nil => exact h.root
    | cons d u ih =>
      rw [List.reverse_cons]
      cases d
      · exact (h.step u.reverse).2.1.trans (congrArg (· ++ [false]) ih)
      · exact (h.step u.reverse).2.2.trans (congrArg (· ++ [true]) ih)
  funext u
  have hu : β u = u := by simpa using node u.reverse
  exact (h.step u).1.trans (congrArg t hu)

def finite (B : Aut l) : Source l where
  Q := B.Q
  initial q := B.initial q
  delta a q x y := B.delta a q x y
  priority := B.priority
  bound := cap B
  bounded := priority_lt B

end Joint

open Joint in
theorem spoilers (solve : ∀ (G : Index.Pair.Game) (m : Bool → Nat),
    G.bounded G.ongoing m → G.Solved G.ongoing)
    {l : Nat} (Y : Aut l) : Spoilers Y := by
  have solved (B : Source l) := solve (B.game Y) _ (B.game_bounded Y)
  constructor
  · intro t no
    obtain ⟨g,good⟩ := (fixed t).avoid Y (solved _) (by
      intro s β h
      rw [fixed_unique h]
      exact no)
    exact ⟨_,good t _ (fixed_run t)⟩
  · intro B disjoint
    obtain ⟨g,good⟩ := (finite B).avoid Y (solved _) (by
      intro t β h
      exact disjoint t ⟨β,⟨h.root,h.step⟩,h.parity⟩)
    exact ⟨g, fun t β h => good t β ⟨h.1.1,h.1.2,h.2⟩⟩

end Index.Guide
