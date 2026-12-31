import Index.Pair.Game

/-! Winning plans glued across local exits. A new component plan
starts only on an additional local stop, never on a global exit. -/
namespace Index.Pair.Game
open Ranks Round

variable {G : Game} {E : G.Exit}

private theorem fair_of_tail {v : Nat → G.V} (N : Nat)
    (tail : G.fair (fun n => v (N+n))) : G.fair v := by
  intro i
  obtain ⟨e,even,freq,n,bound⟩ := tail i
  refine ⟨e,even,?_,N+n,?_⟩
  · intro j
    obtain ⟨l,jl,eq⟩ := freq j
    exact ⟨N+l,by omega,eq⟩
  · intro j hj
    have := bound (j-N) (by omega)
    dsimp only at this
    rw [show N+(j-N)=j by omega] at this
    exact this

private theorem both_phases {hit : Nat → Prop} {phase : Nat → Bool}
    (flip : ∀ i, hit i → phase (i+1) = !(phase i))
    (keep : ∀ i, ¬hit i → phase (i+1) = phase i)
    (inf : Often hit) (a : Bool) : Often (fun i => phase i = a ∧ hit i) := by
  intro n
  obtain ⟨i,ni,hi⟩ := inf n
  by_cases ai : phase i = a
  · exact ⟨i,ni,ai,hi⟩
  have eq : phase (i+1) = a := by
    rw [flip i hi]
    cases e : phase i <;> cases a <;> simp_all
  obtain ⟨j,⟨ij,hj⟩,first⟩ := least_nat (inf (i+1))
  have same (t : Nat) (it : i+1 ≤ t) (tj : t ≤ j) : phase t = a := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t = i
      · exact h ▸ eq
      have no : ¬hit t := fun ht => Nat.not_le_of_lt (by omega) (first t ⟨by omega,ht⟩)
      rw [keep _ no]
      exact ih (by omega) (by omega)
  exact ⟨j,by omega,same j ij (Nat.le_refl _),hj⟩

namespace Glue
noncomputable section

variable {F : Bool → G.Exit}

/-- Local plans are indexed by their starting vertices, so the sum of
their state spaces is still small even on an infinite arena. -/
private def chosen (F : Bool → G.Exit) (i : Bool)
    (v : {v // G.win (F i) v}) : G.Plan (F i) := v.property.choose

private structure Thread (F : Bool → G.Exit) where
  phase : Bool
  start : {v // G.win (F phase) v}
  state : (chosen F phase start).S

namespace Thread
variable (t : Thread F)

private def beginAt (F : Bool → G.Exit) (i : Bool) (v : G.V)
    (h : G.win (F i) v) : Thread F :=
  ⟨i,⟨v,h⟩,h.choose_spec.choose⟩

private def pos := (chosen F t.phase t.start).pos t.state
private def play := (chosen F t.phase t.start).play t.state
private def stay (d : G.D) : Thread F :=
  ⟨t.phase,t.start,(chosen F t.phase t.start).update t.state d⟩
private def hit (d : G.D) := (F t.phase).stop t.pos t.play d

private theorem begin_pos (i : Bool) (v : G.V) (h : G.win (F i) v) :
    (beginAt F i v h).pos = v := h.choose_spec.choose_spec

private theorem legal : G.legal t.pos t.play :=
  (chosen F t.phase t.start).legal t.state

private theorem localDone (d : G.D) (h : t.hit d) : (F t.phase).ok t.pos t.play d :=
  (chosen F t.phase t.start).done _ d h

private theorem localStep (d : G.D) (h : ¬ t.hit d) :
    (t.stay d).pos = G.next t.pos t.play d :=
  (chosen F t.phase t.start).step _ d h

private theorem stay_fair (s : Nat → Thread F) (d : Nat → G.D)
    (no : ∀ n, ¬(s n).hit (d n)) (up : ∀ n, s (n+1) = (s n).stay (d n)) :
    G.fair (fun n => (s n).pos) := by
  let P := chosen F (s 0).phase (s 0).start
  let u (n : Nat) : P.S :=
    Nat.rec (motive := fun _ => P.S) (s 0).state (fun i a => P.update a (d i)) n
  have same (n : Nat) : s n = ⟨(s 0).phase,(s 0).start,u n⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [up, ih]
      rfl
  have eq : (fun n => (s n).pos) = (fun n => P.pos (u n)) := by
    funext n
    exact congrArg Thread.pos (same n)
  rw [eq]
  apply P.inf u d _ (fun n => rfl)
  intro n
  have h := no n
  rw [same n] at h
  exact h

end Thread

/-- A local success at a global exit must be a global success.
Every other local success leads into the opposite winning region.
Infinite alternation must force both parity conditions. -/
private structure Rules (E : G.Exit) (F : Bool → G.Exit) : Prop where
  stop : ∀ i v u d, E.stop v u d → (F i).stop v u d
  done : ∀ i v u d, E.stop v u d → (F i).ok v u d → E.ok v u d
  resume : ∀ i v u d, ¬ E.stop v u d → (F i).stop v u d → (F i).ok v u d →
    G.win (F (!i)) (G.next v u d)
  cycle : ∀ (v : Nat → G.V) (u : Nat → G.U) (d : Nat → G.D),
    (∀ n, G.legal (v n) (u n)) → (∀ n, ¬E.stop (v n) (u n) (d n)) →
    (∀ i, Often (fun n => (F i).stop (v n) (u n) (d n))) → G.fair v

namespace Rules
variable (R : Rules E F)

open scoped Classical in
private def update (t : Thread F) (d : G.D) : Thread F :=
  if h : ¬ E.stop t.pos t.play d ∧ t.hit d then
    Thread.beginAt F (!t.phase) (G.next t.pos t.play d)
      (R.resume t.phase t.pos t.play d h.1 h.2 (t.localDone d h.2))
  else t.stay d

private theorem update_eq (t : Thread F) (d : G.D)
    (openEdge : ¬E.stop t.pos t.play d) (hit : t.hit d) :
    R.update t d = Thread.beginAt F (!t.phase) (G.next t.pos t.play d)
      (R.resume t.phase t.pos t.play d openEdge hit (t.localDone d hit)) := by
  rw [update, dite_eq_left ⟨openEdge,hit⟩]

private theorem stay_eq (t : Thread F) (d : G.D) (miss : ¬t.hit d) :
    R.update t d = t.stay d := by
  rw [update, dite_eq_right (fun h => miss h.2)]

private theorem infinite (s : Nat → Thread F) (d : Nat → G.D)
    (no : ∀ n, ¬E.stop (s n).pos (s n).play (d n))
    (up : ∀ n, s (n+1) = R.update (s n) (d n)) :
    G.fair (fun n => (s n).pos) := by
  by_cases inf : Often (fun n => (s n).hit (d n))
  · apply R.cycle _ (fun n => (s n).play) d (fun n => (s n).legal) no
    have flip (n : Nat) (hit : (s n).hit (d n)) : (s (n+1)).phase = !(s n).phase := by
      rw [up,R.update_eq _ _ (no n) hit]
      rfl
    have keep (n : Nat) (miss : ¬(s n).hit (d n)) : (s (n+1)).phase = (s n).phase := by
      rw [up,R.stay_eq _ _ miss]
      rfl
    intro i n
    obtain ⟨j,nj,eq,h⟩ := both_phases (phase := fun n => (s n).phase) flip keep inf i n
    refine ⟨j,nj,?_⟩
    rw [← eq]
    exact h
  · obtain ⟨N,last⟩ := not_often inf
    apply fair_of_tail N
    apply Thread.stay_fair (fun n => s (N+n)) (fun n => d (N+n))
    · exact fun n => last _ (by omega)
    · intro n
      exact (up (N+n)).trans (R.stay_eq _ _ (last _ (by omega)))

private def plan : G.Plan E where
  S := Thread F
  pos := Thread.pos
  play := Thread.play
  update := R.update
  legal := Thread.legal
  done t d stop := R.done _ _ _ _ stop (t.localDone d (R.stop _ _ _ _ stop))
  step t d openEdge := by
    by_cases h : t.hit d
    · rw [R.update_eq _ _ openEdge h]
      exact Thread.begin_pos _ _ _
    · rw [R.stay_eq _ _ h]
      exact t.localStep d h
  inf := R.infinite

include R in
private theorem wins (i : Bool) : Sub (G.win (F i)) (G.win E) := by
  intro v hv
  exact ⟨R.plan,Thread.beginAt F i v hv,Thread.begin_pos i v hv⟩

end Rules
end
end Glue

/-- Alternate between the two local plans whenever the monitored
highest priority is seen. If switches continue forever then each
even top priority occurs infinitely often. -/
theorem alternate {m : Bool → Nat} (bd : G.bounded E m)
    (even : ∀ i, m i % 2 = 1) (Z : Region G.V)
    (good : ∀ v, Z v → ∀ i, G.win (G.cut E m i Z) v) :
    Sub Z (G.win E) := by
  let F (i : Bool) := G.cut E m i Z
  have rules : Glue.Rules E F := by
    refine ⟨fun _ _ _ _ h => .inl h,fun _ _ _ _ h ok => ok.1 h,
      fun i _ _ _ no _ ok => good _ (ok.2 no) (!i),?_⟩
    intro v u d legal no freq i
    have parity := even i
    refine ⟨m i - 1,by omega,?_,0,?_⟩
    · intro n
      obtain ⟨j,nj,hit⟩ := freq i n
      have top : G.pr i (v j) + 1 = m i := Or.resolve_left hit (no j)
      exact ⟨j,nj,by dsimp only; omega⟩
    · intro n _
      have top := bd _ _ _ (legal n) (no n) i
      dsimp only
      omega
  exact fun v hv => rules.wins false v (good v hv false)

/-- Commit to a plan for the original game on the first additional
local stop. The second phase has no additional stops. -/
theorem restart (m : Bool → Nat) (i : Bool) (Z : Region G.V)
    (incl : Sub Z (G.win E)) : Sub (G.win (G.cut E m i Z)) (G.win E) := by
  let F := fun j : Bool => if j then E else G.cut E m i Z
  have rules : Glue.Rules E F := by
    constructor
    · intro j _ _ _ h
      cases j
      · exact .inl h
      · exact h
    · intro j _ _ _ h ok
      cases j
      · exact ok.1 h
      · exact ok
    · intro j _ _ _ no hit ok
      cases j
      · exact incl _ (ok.2 no)
      · exact False.elim (no hit)
    · intro v u d _ no freq
      obtain ⟨n,_,stop⟩ := freq true 0
      exact False.elim (no n stop)
  exact rules.wins false

end Index.Pair.Game
