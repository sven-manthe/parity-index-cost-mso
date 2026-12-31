import Cost.UpperStep

namespace Cost.Upper
open Row Index.Round
variable {α : Type} {T : Tree α} {m : Nat}
variable (A : ∀ r, Live T r → Nonempty (Plan T m r))

def nameOf : Loc → Bool
  | .row _ a | .digit _ _ a _ => a
  | .halt => false

/-- A round exit is a listed reply, with the mark's actual effective index.
The Boolean output says whether this is a side exit. -/
inductive ExitAt (T : Tree α) (X : Deco) (m : Nat)
    (r : Addr) (p : Nat) (chosen : Mark) :
    Loc → Nat → Op → Loc → Nat → Mark → Nat → Bool → Prop
  | main {a f u o s d}
      (move : Main true (Exc T X r p chosen) a f (decide (p < s)) u o)
      (valid : Valid T r chosen) (eff : Effective T r chosen d) (ge : p+2 ≤ d)
      (cont : ¬ T.stop r chosen) :
      ExitAt T X m r p chosen (.digit r p a f) s o (.row (r ++ [chosen]) u)
        (afterMain m s o) chosen d false
  | side {h a f y u o s d} (le : h ≤ p)
      (move : Side a f (decide (h < s)) y o)
      (valid : Valid T r ⟨y,h⟩) (eff : Effective T r ⟨y,h⟩ d)
      (cont : ¬ T.stop r ⟨y,h⟩) :
      ExitAt T X m r p chosen (.digit r h a f) s o (.row (r ++ [⟨y,h⟩]) u)
        (afterSide m s d y o) ⟨y,h⟩ d true

variable {A}
theorem link_not_halt {x y : State A} {o} (h : Link A x o y) : x.loc ≠ .halt := by
  intro eq
  have move := h
  unfold Link at move
  rw [eq] at move
  cases move

theorem State.digit_data {x : State A} {r h a f} (atDigit : x.loc = .digit r h a f) :
    Live T r ∧ f = decide (x.control < h) := by
  obtain ⟨l,s,z,g⟩ := x
  dsimp at atDigit ⊢
  subst l
  cases g
  exact ⟨‹Live T r›,‹f = decide (s < h)›⟩

theorem State.row_live {x : State A} {r a} (atRow : x.loc = .row r a) : Live T r := by
  obtain ⟨l,s,z,g⟩ := x
  dsimp at atRow
  subst l
  cases g
  assumption

theorem link_from_row {x y : State A} {o r a} (h : Link A x o y)
    (atRow : x.loc = .row r a) :
    ∃ p e, decoration A r = .test p e ∧ y.loc = .digit r 0 a false ∧
      y.control = x.control ∧ o = .skip := by
  obtain ⟨l,s,z,g⟩ := y
  have move := h
  unfold Link at move
  dsimp only at move ⊢
  rw [atRow] at move
  cases move
  exact ⟨_,_,‹decoration A r = _›,rfl,rfl,rfl⟩

theorem link_from_digit {x y : State A} {o r h a f p e} (step : Link A x o y)
    (atDigit : x.loc = .digit r h a f) (test : decoration A r = .test p e)
    (alive : y.loc ≠ .halt) :
    (∃ u g, y.loc = .digit r (h+1) u g ∧ h < p ∧
      y.control = x.control ∧ o ≠ .reset ∧
      (p+2 ≤ m → x.control = m → a = true → u = true)) ∨
    (∃ mark d side, ExitAt T (decoration A) m r p e
      x.loc x.control o y.loc y.control mark d side) := by
  obtain ⟨hr,hf⟩ := State.digit_data atDigit
  obtain ⟨l,s,z,g⟩ := y
  have move := step
  unfold Link at move
  dsimp only at move alive ⊢
  rw [atDigit] at move
  cases move with
  | @more _ _ _ _ p' e' u _ _ ht lt op =>
    obtain ⟨rfl,rfl⟩ := Choice.test.inj (ht.symm.trans test)
    left
    cases op with
    | skip _ => exact ⟨_,_,rfl,lt,by simp [afterMain],by decide,fun _ _ h => h⟩
    | pay _ notHigh _ =>
      refine ⟨_,_,rfl,lt,by simp [afterMain],by decide,fun room hs _ => ?_⟩
      have := of_decide_eq_false notHigh
      omega
    | reset last _ => cases last
  | @main _ _ _ _ e' u _ _ ht op =>
    obtain ⟨rfl,rfl⟩ := Choice.test.inj (ht.symm.trans test)
    have htest := (decoration_at A hr).symm.trans test
    obtain ⟨_,_,_,valid,cont,d,eff,ge⟩ := (assign A r hr).test_data htest
    exact .inr ⟨_,d,false,by rw [atDigit]; exact .main op valid eff ge cont⟩
  | @side _ _ _ _ p' e' y' u _ _ d ht le op valid eff =>
    obtain ⟨rfl,rfl⟩ := Choice.test.inj (ht.symm.trans test)
    have cont : ¬ T.stop r ⟨y',h⟩ := by
      intro bad
      exact alive (by simp [dest,bad])
    exact .inr ⟨⟨y',h⟩,d,true,by
      rw [atDigit]
      simpa only [dest, ite_eq_right cont] using ExitAt.side le op valid eff cont⟩

namespace ExitAt
variable {X : Deco} {r : Addr} {p : Nat} {e : Mark}
variable {l l' : Loc} {c c' : Nat} {o : Op} {mark : Mark} {d : Nat} {side : Bool}

theorem target (E : ExitAt T X m r p e l c o l' c' mark d side) :
    l' = .row (r ++ [mark]) (nameOf l') := by cases E <;> rfl

theorem valid (E : ExitAt T X m r p e l c o l' c' mark d side) :
    Valid T r mark := by cases E <;> assumption

theorem effective (E : ExitAt T X m r p e l c o l' c' mark d side) :
    Effective T r mark d := by cases E <;> assumption

theorem cont (E : ExitAt T X m r p e l c o l' c' mark d side) :
    ¬ T.stop r mark := by cases E <;> assumption

theorem mainMark (E : ExitAt T X m r p e l c o l' c' mark d false) :
    mark = e := by cases E; rfl

theorem sideBound (E : ExitAt T X m r p e l c o l' c' mark d true) :
    d < p+2 := by
  cases E
  rename_i h a f y u le valid cont move eff
  have b := effective_bound eff
  dsimp at b
  omega

theorem sideSlot (E : ExitAt T X m r p e l c o l' c' mark d true) :
    mark.slot ≤ p := by cases E; assumption

theorem reset_control (E : ExitAt T X m r p e l c .reset l' c' mark d side) :
    c' = m := by cases E <;> rfl

theorem main_reset_name (E : ExitAt T X m r p e l c .reset l' c' mark d false) :
    nameOf l' = true := by cases E; cases ‹Main _ _ _ _ _ _ _›; rfl

theorem mainBound (E : ExitAt T X m r p e l c o l' c' mark d false) :
    p+2 ≤ d := by cases E; assumption

theorem staysC (E : ExitAt T X m r p e l c o l' c' mark d false)
    (room : p+2 ≤ m) (full : c = m) (name : nameOf l = true)
    (frozen : ∀ r h a f, l = .digit r h a f → f = decide (c < h)) :
    ¬ Exc T X r p e ∧ c' = m ∧ nameOf l' = true := by
  cases E with
  | @main a f u _ _ _ move _ _ _ _ =>
    have freeze := frozen _ _ _ _ rfl
    have nf : f = false := by rw [full] at freeze; simpa [show ¬ m < p by omega] using freeze
    have hi : decide (p < c) = true := by simp [full,show p < m by omega]
    cases move with
    | skip ok =>
      exact ⟨fun exc => ok ⟨rfl,exc,name,nf,hi⟩,by simp [afterMain,full],name⟩
    | pay _ notHigh _ => simp [hi] at notHigh
    | reset _ source =>
      exact ⟨fun exc => by
        have ha : a = false := source.mpr exc
        change a = true at name
        simp [ha] at name, by simp [afterMain],rfl⟩

theorem lowerControl (E : ExitAt T X m r p e l c o l' c' mark d side)
    {k : Nat} (km : k ≤ m) (bound : k ≤ c) (yes : mark.yes = true → k < d) :
    k ≤ c' := by
  cases E with
  | main _ _ _ _ _ =>
    simp only [afterMain]
    split <;> assumption
  | side _ _ _ _ _ =>
    simp only [afterSide]
    split
    · exact km
    · split
      · have := yes ‹_›
        omega
      · exact bound

theorem no_requires_small (E : ExitAt T X m r p e l c o l' c' mark d true)
    (no : mark.yes = false)
    (frozen : ∀ r h a f, l = .digit r h a f → f = decide (c < h)) :
    c < d := by
  cases E with
  | side _ op _ eff _ =>
    have hf := frozen _ _ _ _ rfl
    dsimp at no
    simp [Effective,no] at eff
    subst d
    cases op with
    | pay _ _ => cases no
    | reset froze => exact of_decide_eq_true (hf.symm.trans froze)
    | skip froze _ _ => exact of_decide_eq_true (hf.symm.trans froze)

end ExitAt

section Sequence
variable {s : Nat → State A} {o : Nat → Op}
variable (links : ∀ i, Link A (s i) (o i) (s (i+1)))

structure Passage (s : Nat → State A) (o : Nat → Op) (n : Nat)
    (r : Addr) (p : Nat) (chosen : Mark) where
  last : Nat
  mark : Mark
  index : Nat
  side : Bool
  later : n ≤ last
  exit : ExitAt T (decoration A) m r p chosen
    (s last).loc (s last).control (o last)
    (s (last+1)).loc (s (last+1)).control mark index side
  control : (s last).control = (s n).control
  keepsC : (s n).control = m → nameOf (s n).loc = true → nameOf (s last).loc = true
  quiet : ∀ i, n ≤ i → i < last → o i ≠ .reset

include links in
theorem finishDigit {r h a f p e n} (atDigit : (s n).loc = .digit r h a f)
    (test : decoration A r = .test p e) (le : h ≤ p) :
    Nonempty (Passage s o n r p e) := by
  have live := (State.digit_data atDigit).1
  have room := (assign A r live).col_bound
  rw [test_column A live test] at room
  generalize he : p-h = budget
  induction budget using Nat.strongRecOn generalizing n h a f with
  | ind budget ih =>
    rcases link_from_digit (links n) atDigit test (link_not_halt (links (n+1))) with
      ⟨u,g,atNext,lt,same,noreset,stays⟩ | ⟨mark,d,side,exit⟩
    · obtain ⟨P⟩ := ih (p-(h+1)) (by omega) atNext (by omega) rfl
      have later : n ≤ P.last := Nat.le_trans (Nat.le_succ _) P.later
      refine ⟨{ last := P.last
                mark := P.mark
                index := P.index
                side := P.side
                later := later
                exit := P.exit
                control := P.control.trans same
                keepsC := ?_
                quiet := ?_ }⟩
      · intro sm na
        rw [atDigit] at na
        exact P.keepsC (same.trans sm) (by rw [atNext]; exact stays room sm na)
      · intro i hi hb
        by_cases eq : i = n
        · exact eq ▸ noreset
        · exact P.quiet i (by omega) hb
    · exact ⟨⟨n,mark,d,side,Nat.le_refl _,exit,rfl,fun _ h => h,fun _ hl hr => by omega⟩⟩

structure Cut (s : Nat → State A) where
  time : Nat
  addr : Addr
  name : Bool
  atRow : (s time).loc = .row addr name

include links in
theorem cut_exists (n : Nat) : Nonempty (Cut s) := by
  have h := link_not_halt (links n)
  cases eq : (s n).loc with
  | row r a => exact ⟨⟨n,r,a,eq⟩⟩
  | halt => exact False.elim (h eq)
  | digit r j a f =>
    obtain ⟨p,e,test,le⟩ :
        ∃ p e, decoration A r = .test p e ∧ j ≤ p := by
      have step := links n
      unfold Link at step
      rw [eq] at step
      -- The actual instruction and digit bound are readable from the source
      -- invariant and from the existence of a next edge.
      generalize hstate : s (n+1) = y at step
      obtain ⟨l,u,z,g⟩ := y
      dsimp only at step
      cases step with
      | more test lt _ => exact ⟨_,_,test,Nat.le_of_lt lt⟩
      | main test _ => exact ⟨_,_,test,Nat.le_refl _⟩
      | side test le _ _ _ => exact ⟨_,_,test,le⟩
    obtain ⟨P⟩ := finishDigit links eq test le
    exact ⟨⟨P.last+1,r ++ [P.mark],_,P.exit.target⟩⟩

structure RoundPassage (c : Cut s) where
  column : Nat
  chosen : Mark
  test : decoration A c.addr = .test column chosen
  pass : Passage s o (c.time+1) c.addr column chosen
  entryControl : (s (c.time+1)).control = (s c.time).control
  entryName : nameOf (s (c.time+1)).loc = c.name
  entrySkip : o c.time = .skip

include links in
theorem round_exists (c : Cut s) : Nonempty (RoundPassage (o := o) c) := by
  obtain ⟨p,e,test,atDigit,control,skip⟩ := link_from_row (links c.time) c.atRow
  obtain ⟨P⟩ := finishDigit links atDigit test (Nat.zero_le p)
  exact ⟨⟨p,e,test,P,control,by rw [atDigit]; rfl,skip⟩⟩

def RoundPassage.target {c : Cut s} (R : RoundPassage (o := o) c) : Cut s :=
  ⟨R.pass.last+1,c.addr ++ [R.pass.mark],_,R.pass.exit.target⟩

end Sequence

end Cost.Upper
