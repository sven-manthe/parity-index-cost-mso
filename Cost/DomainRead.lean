import Cost.DomainStretch

namespace Index.Domain
open Factor Challenge
open Factor.Odd (pref pref_succ)

def below {X : Type} (t : Addr → X) (u : Addr) := fun v => t (u++v)
theorem below_append {X : Type} (t : Addr → X) (u v : Addr) :
    below t (u++v) = below (below t u) v := by funext a; simp [below]

def OnPath (f : Addr → Nat) (u w : Addr) (k : Nat) :=
  (∃ i, i < w.length ∧ f (u ++ w.take i) = k) ∧
  ∀ i, i < w.length → f (u ++ w.take i) ≤ k

theorem OnPath.segment {f : Addr → Nat} {u w : Addr} {k i j : Nat} {δ : Word.Ray}
    (h : OnPath f u w k) (start : pref δ i = u) (stop : pref δ j = u ++ w) :
    Peak (fun n => f (pref δ n)) i j k := by
  have si : u.length = i := by rw [← start]; simp [pref]
  have sj : j = i + w.length := by simpa [pref,si] using congrArg List.length stop
  have eq (a : Nat) (lt : a < w.length) : pref δ (i+a) = u ++ w.take a := by
    have e := congrArg (List.take (i+a)) stop
    rw [List.take_append] at e
    simpa [pref,← List.map_take,List.take_of_length_le (show u.length ≤ i+a by omega),List.take_range,sj,si,Nat.min_eq_left (show i+a ≤ i+w.length by omega)] using e
  constructor
  · obtain ⟨a,lt,hit⟩ := h.1
    exact ⟨i+a,by omega,by omega,(congrArg f (eq a lt)).trans hit⟩
  · intro a ha lt
    dsimp only
    rw [← Nat.add_sub_of_le ha,eq _ (by omega)]
    exact h.2 _ (by omega)

inductive Live (p : Paint) : Addr → Prop
  | root : Live p []
  | next {u} (d : Bool) : Live p u → p u ≠ 0 → Live p (u++[d])

def Visits (δ : Word.Ray) (u : Addr) := pref δ u.length = u

theorem Visits.next {δ : Word.Ray} {u : Addr} (h : Visits δ u) :
    Visits δ (u ++ [δ u.length]) := by
  unfold Visits
  simp only [List.length_append,List.length_cons,List.length_nil,pref_succ,showEq]
where
  showEq : pref δ u.length = u := h

namespace Route
variable (R : Route) (δ : Word.Ray)

def walk : Nat → Addr
  | 0 => []
  | i+1 => let u := walk i; u ++ [δ (R.atNode u).length != R.swap]

def readRay (i : Nat) := δ (R.atNode (R.walk δ i)).length != R.swap

theorem read_pref (i : Nat) : pref (R.readRay δ) i = R.walk δ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pref_succ,ih]; rfl

theorem through {p : Paint} (start : Visits δ R.access)
    (step : ∀ a, Live p a → Visits δ (R.atNode a) →
      p a ≠ 0 ∧ Visits δ (R.atNode a ++ R.path (δ (R.atNode a).length != R.swap))) :
    ∀ i, let u := pref (R.readRay δ) i; Live p u ∧ Visits δ (R.atNode u) ∧ p u ≠ 0 := by
  intro i
  rw [read_pref]
  induction i with
  | zero => exact ⟨.root,start,(step [] .root start).1⟩
  | succ i ih =>
    obtain ⟨live,visit,h⟩ := ih
    have d := (step _ live visit).2
    rw [walk]
    exact ⟨.next _ live h,by rw [child]; exact d,(step _ (.next _ live h)
      (by rw [child]; exact d)).1⟩

end Route
end Index.Domain
