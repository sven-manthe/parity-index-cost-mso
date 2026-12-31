import Cost.TestWord

namespace Cost.Multi.Game
open Index Index.Round Index.Factor
variable {l : Nat} {G : Game l} {t : InputTree l} {T : G.Table} {mark : G.Marks}
  {δ : Word.Ray} {n i b : Nat} {w : Nat → G.W}

def amount (x : Nat → G.Symbol) (w : Nat → G.W) (c : G.C) :=
  bCount (fun i => command (w i) (x i) c)

theorem low_iff :
    (tester mark).low (input t T δ) b ↔
      ∃ w : Nat → G.W, launch (w 0) = true ∧
        (∀ i, allowed mark (w i) (input t T δ i) (w (i+1)) = true) ∧
        MaxEven (fun i => paint (w i) (input t T δ i)) ∧
        ∀ c n, amount (input t T δ) w c n ≤ b := Iff.rfl

theorem delayed_zero {x : Nat → G.Symbol} (seek : ∀ i < n, w i = .seek) (c : G.C) :
    amount x w c n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (command (w n) (x n) c).apply (amount x w c n) = _
    rw [seek n (by omega)]
    exact ih (fun i hi => seek i (by omega))

theorem launch_at (initial : launch (w 0) = true)
    (step : ∀ i, allowed mark (w i) (input t T δ i) (w (i+1)) = true)
    (even : MaxEven (fun i => paint (w i) (input t T δ i))) :
    ∃ n q a, (∀ i < n, w i = .seek) ∧ w n = .active true q G.initial a ∧
      mark (t (Odd.pref δ n)) q = true := by
  have some : ∃ n, w n ≠ .seek := by
    apply Classical.byContradiction
    intro stuck
    obtain ⟨e,ev,freq,_⟩ := even
    obtain ⟨i,_,hit⟩ := freq 0
    have eq : w i = .seek := Classical.byContradiction (fun h => stuck ⟨i,h⟩)
    simp [eq,paint] at hit
    omega
  obtain ⟨n,ne,first⟩ := least_nat some
  have seeks (i) (hi : i < n) : w i = .seek :=
    Classical.byContradiction (fun h => Nat.not_le_of_lt hi (first _ h))
  have start : launch (w n) = true := by
    cases n with
    | zero => exact initial
    | succ n =>
      have s := step n
      rw [seeks _ (by omega)] at s
      exact s
  have atN := step n
  cases eq : w n with
  | seek => contradiction
  | done => simp [eq,launch] at start
  | active b q m a =>
    simp [eq,launch] at start
    obtain ⟨rfl,rfl⟩ := start
    rw [eq] at atN
    exact ⟨n,q,a,seeks,eq,(allowed_active.mp atN).1 rfl⟩

def extract (δ : Word.Ray) (n : Nat) (w : Nat → G.W) (q₀ : G.Q) (a₀ : G.U) : G.Play :=
  ⟨fun i => match w (n+i) with
    | .active _ q m _ => ((Odd.pref δ (n+i),q),m)
    | _ => (([],q₀),G.initial),
   fun i => match w (n+i) with
    | .active _ _ _ a => a
    | _ => a₀⟩

def Active (w : G.W) := ∃ first q m a, w = .active first q m a

variable {q₀ : G.Q} {a₀ : G.U}
theorem reading (step : ∀ i, allowed mark (w i) (input t T δ i) (w (i+1)) = true)
    (active : Active (w (n+i))) :
    let r := extract δ n w q₀ a₀
    paint (w (n+i)) (input t T δ (n+i)) = r.color t T i ∧
    (r.End t i ∨ (r.Step t T i ∧ Active (w (n+(i+1))) ∧
      command (w (n+i)) (input t T δ (n+i)) = r.op t T i)) := by
  obtain ⟨first,q,m,a,eq⟩ := active
  have st := step (n+i)
  rw [eq] at st
  obtain ⟨_,en,edge⟩ := allowed_active.mp st
  refine ⟨by simp only [eq,paint,Play.color,Play.response,answer,input,letter,extract,prAt],?_⟩
  rcases edge with ⟨off,dir,a',next⟩|⟨empty,_⟩
  · right
    rw [Nat.add_assoc] at next
    have listed : G.offered (t (Odd.pref δ (n+i))) q a (T (Odd.pref δ (n+i)) q m a).1 = true := off
    refine ⟨⟨?_,?_,?_⟩,⟨_,_,_,_,next⟩,?_⟩
    · simpa only [extract,eq] using en
    · simp only [Play.response,answer,extract,eq]
      exact off
    · simp only [extract,eq,after,answer,nextPos,dir,← Nat.add_assoc,Odd.pref_succ]
      rw [← Nat.add_assoc] at next
      rw [next]
    · simp only [extract,eq,command,input,letter,listed,↓reduceIte,Play.op,opAt,Play.response,answer]
  · left
    simp only [Play.End,extract,eq]
    exact ⟨en,empty⟩


theorem to_play (h : (tester mark).low (input t T δ) b) :
    ∃ p, G.Marked t mark p ∧ G.Cheap t T p b := by
  obtain ⟨w,init,step,even,small⟩ := low_iff.mp h
  obtain ⟨n,q,a,seeks,start,marked⟩ := launch_at init step even
  let r := extract δ n w q a
  refine ⟨(Odd.pref δ n,q),marked,r,by simp [r,extract,start],?_⟩
  have act (i) (no : ∀ j < i, ¬r.End t j) : Active (w (n+i)) := by
    induction i with
    | zero => exact ⟨_,_,_,_,start⟩
    | succ i ih =>
      have live := reading (q₀ := q) (a₀ := a) step (ih (fun j hj => no j (by omega)))
      exact (live.2.resolve_left (no i (by omega))).2.1
  have cont (i) (no : ∀ j ≤ i, ¬r.End t j) :=
    (reading (q₀ := q) (a₀ := a) step (act i (fun j hj => no j (by omega)))).2.resolve_left
      (no i (Nat.le_refl _))
  have cap (i) (no : ∀ j < i, ¬r.End t j) (c) : r.value t T i c ≤ b := by
    suffices eq : amount (input t T δ) w c (n+i) = r.value t T i c from
      eq ▸ small c (n+i)
    induction i with
    | zero => exact delayed_zero seeks c
    | succ i ih =>
      rw [← Nat.add_assoc]
      change (command (w (n+i)) (input t T δ (n+i)) c).apply (amount _ _ _ (n+i)) =
        (r.op t T i c).apply (r.value t T i c)
      rw [(cont i (fun j hj => no j (by omega))).2.2,ih (fun j hj => no j (by omega))]
  by_cases ends : ∃ i, r.End t i
  · obtain ⟨i,last,first⟩ := least_nat ends
    have no (j) (hj : j < i) := fun h => Nat.not_le_of_lt hj (first _ h)
    exact .inl ⟨i,last,fun j hj => (cont j (fun k hk => no k (by omega))).1,
      fun j hj => cap j (fun k hk => no k (by omega))⟩
  have no (j) : ¬r.End t j := fun h => ends ⟨j,h⟩
  exact .inr ⟨fun i => (cont i (fun j _ => no j)).1,
    (shift n (fun i => (reading (q₀ := q) (a₀ := a) step (act i (fun j _ => no j))).1)).mp even,
    fun i => cap i (fun j _ => no j)⟩

end Cost.Multi.Game
