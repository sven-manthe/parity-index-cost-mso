import Cost.MachineLocalPath

namespace Cost.Machine.Shape.Answer
open Index Index.Factor Row.Binary

variable {G : Game} (t : G.Tree) (U : G.Table) (q : Nat → G.Pos) (a : Nat → G.Move)

def dir (i : Nat) :=
  (G.edge (t (q i).1) (q i).2 (a i) (U.reply (q i) (a i))).1

def Step (i : Nat) :=
  Game.legal t (q i) (a i) ∧ Game.listed t (q i) (a i) (U.reply (q i) (a i)) ∧
  q (i+1) = Game.dest t (q i) (a i) (U.reply (q i) (a i))

def Plain (i : Nat) := Step t U q a i ∧ ¬ Game.Marked t U (q i) (a i)

def stamp (p : Nat → Phase) (hot : Nat → Bool) (i : Nat) : Record G :=
  ⟨(q i).2,a i,p i,hot i⟩

def At (i : Nat) := Odd.pref (dir t U q a) i = (q i).1

variable {t U q a} {i n : Nat} {p : Nat → Phase} {hot : Nat → Bool}
  {root : Fin G.states} {Z : Monadic}

theorem location (init : q 0 = ([],root)) (steps : ∀ j < i, Step t U q a j) :
    At t U q a i := by
  induction i with
  | zero => simp [At,init]
  | succ i ih =>
    unfold At at *
    rw [Odd.pref_succ,ih (fun j lt => steps j (by omega)),(steps i (by omega)).2.2]
    rfl

theorem following (loc : At t U q a i) (go : Step t U q a i) :
    (Odd.pref (dir t U q a) i ++ [dir t U q a i],(q (i+1)).2) =
      Game.dest t (q i) (a i) (U.reply (q i) (a i)) := by
  rw [loc,go.2.2]
  rfl

theorem working (loc : At t U q a i) (go : Step t U q a i) (now : p i = .work)
    (alive : p (i+1) ≠ .dead) (hit : p (i+1) = .done ↔ Game.Marked t U (q i) (a i))
    (charge : hot (i+1) = true → Game.action t U (q i) (a i) ≠ .reset →
      hot i = true ∧ (Game.action t U (q i) (a i) = .pay → Z (q (i+1)).1)) :
    Link t U Z (Odd.pref (dir t U q a) i) (stamp q a p hot i)
      (dir t U q a i) (stamp q a p hot (i+1)) := by
  have eq := following loc go
  have tgt : Odd.pref (dir t U q a) i ++ [dir t U q a i] = (q (i+1)).1 :=
    (congrArg Prod.fst eq).trans (congrArg Prod.fst go.2.2).symm
  simp only [Link,stamp,now,tgt]
  rw [loc]
  exact ⟨⟨go.1,go.2.1,go.2.2⟩,alive,hit,charge⟩

theorem simple (init : q 0 = ([],root)) (path : ∀ j < n, Plain t U q a j) (lt : i < n)
    (now : p i = .work) (alive : (p (i+1)).initial) :
    Link t U Z (Odd.pref (dir t U q a) i) (stamp q a p (fun _ => false) i)
      (dir t U q a i) (stamp q a p (fun _ => false) (i+1)) := by
  have loc := location (i := i) init (fun j jl => (path j (by omega)).1)
  exact working loc (path i lt).1 now alive.2 (iff_of_false alive.1 (path i lt).2)
    (by simp)

theorem stop_stream (init : q 0 = ([],root)) (path : ∀ j < n, Plain t U q a j)
    (exit : Game.legal t (q n) (a n) ∧ ¬ ∃ r, Game.listed t (q n) (a n) r) :
    ∃ δ x, Stream t U root Z δ x := by
  let p := fun i => if i < n then Phase.work else if i = n then .stop else .dead
  refine ⟨dir t U q a,stamp q a p (fun _ => false),congrArg Prod.snd init,?_,?_,n,?_⟩
  · cases n <;> simp [stamp,p,Phase.initial]
  · intro i
    rcases Nat.lt_trichotomy i n with lt|eq|after
    · apply simple init path lt (by simp [p,lt])
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt lt) with l|e
      · simp [p,l,Phase.initial]
      · simp [p,show i+1 = n from e,Phase.initial]
    · subst i
      have loc := location (i := n) init (fun j jl => (path j jl).1)
      rw [loc]
      simp [Link,stamp,p,exit.1,exit.2]
    · simp [Link,stamp,p,show ¬i < n by omega,show i ≠ n by omega,
        show ¬i+1 < n by omega,show i+1 ≠ n by omega]
  · simp [stamp,p,Phase.success]

theorem quiet_stream (init : q 0 = ([],root)) (path : ∀ j, Plain t U q a j)
    (silent : ∀ i ≥ n, Game.action t U (q i) (a i) = .skip) :
    ∃ δ x, Stream t U root Z δ x := by
  let p := fun i => if i < n then Phase.work else .quiet
  refine ⟨dir t U q a,stamp q a p (fun _ => false),congrArg Prod.snd init,?_,?_,n,?_⟩
  · cases n <;> simp [stamp,p,Phase.initial]
  · intro i
    by_cases early : i < n
    · apply simple init (fun j _ => path j) early (by simp [p,early])
      by_cases last : i+1 < n <;> simp [p,last,Phase.initial]
    · have loc := location (i := i) init (fun j _ => (path j).1)
      have eq := following loc (path i).1
      rw [loc] at eq ⊢
      simp only [Link,stamp,p,ite_eq_right early,ite_eq_right (show ¬ i+1 < n by omega)]
      exact ⟨⟨(path i).1.1,(path i).1.2.1,eq⟩,silent i (by omega),trivial⟩
  · simp [stamp,p,Phase.success]

theorem done_stream (init : q 0 = ([],root)) (path : ∀ j < n, Plain t U q a j)
    (step : Step t U q a n) (mark : Game.Marked t U (q n) (a n))
    (paid : ∀ x, Z x ↔ ∃ i < n+1, Game.action t U (q i) (a i) = .pay ∧
      x = (q (i+1)).1 ∧ ∀ j, i < j → j < n+1 → Game.action t U (q j) (a j) ≠ .reset) :
    ∃ δ x, Stream t U root Z δ x := by
  classical
  let p := fun i => if i ≤ n then Phase.work else if i = n+1 then .done else .dead
  let hot := fun i => decide (∀ j, i ≤ j → j < n+1 → Game.action t U (q j) (a j) ≠ .reset)
  refine ⟨dir t U q a,stamp q a p hot,congrArg Prod.snd init,?_,?_,n+1,?_⟩
  · simp [stamp,p,Phase.initial]
  · intro i
    by_cases le : i ≤ n
    · have go : Step t U q a i := by
        rcases Nat.lt_or_eq_of_le le with l|e
        · exact (path _ l).1
        · exact e.symm ▸ step
      have loc := location (i := i) init (fun j jl => (path _ (by omega)).1)
      apply working loc go (by simp [p,le])
      · rcases Nat.lt_or_eq_of_le le with l|e
        · simp [p,show i+1 ≤ n by omega]
        · simp [p,e,show ¬n+1 ≤ n by omega]
      · rcases Nat.lt_or_eq_of_le le with l|e
        · simp [p,show i+1 ≤ n by omega,(path i l).2]
        · simp [p,e,mark]
      · intro yes keep
        have rest := of_decide_eq_true yes
        refine ⟨?_,fun pay => (paid _).mpr ⟨i,by omega,pay,rfl,rest⟩⟩
        apply decide_eq_true
        intro j lo hi
        rcases Nat.eq_or_lt_of_le lo with eq|lt
        · exact eq ▸ keep
        · exact rest j lt hi
    · by_cases eq : i = n+1
      · subst i
        have warm : hot (n+1) = true := by
          apply decide_eq_true
          intros; omega
        simp [Link,stamp,p,warm,show ¬n+1 ≤ n by omega,show ¬n+1+1 ≤ n by omega]
      · simp [Link,stamp,p,le,eq,show ¬i+1 ≤ n by omega,show i ≠ n by omega]
  · simp [stamp,p,show ¬n+1 ≤ n by omega,Phase.success]

theorem path_local (h : Game.PathWitness t U ([],root) Z) :
    ∃ P, Local t U root Z P := by
  obtain ⟨q,a,init,branches⟩ := h
  have str : ∃ δ x, Stream t U root Z δ x := by
    rcases branches with ⟨n,exit,path⟩|⟨n,path,last,mark,paid⟩|⟨path,n,silent⟩
    · exact stop_stream init path exit
    · exact done_stream init path last mark paid
    · exact quiet_stream init path silent
  obtain ⟨δ,x,valid⟩ := str
  exact ⟨_,stream_local valid⟩

end Cost.Machine.Shape.Answer
