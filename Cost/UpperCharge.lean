import Cost.UpperDecoration

namespace Cost.Upper
open Row Index.Round
variable {α : Type} {T : Tree α} {m : Nat}
variable (A : ∀ r, Live T r → Nonempty (Plan T m r))

/-- The extra unit is available only in the target name of the unique
digit at which a main payment could occur during a commitment. -/
def bonus (p s : Nat) (a : Bool) : Nat :=
  if (s < p ∧ a = true) ∨ (s = p ∧ a = false) then 1 else 0

theorem bonus_le (p s : Nat) (a : Bool) : bonus p s a ≤ 1 := by
  unfold bonus
  split <;> omega

def credit (m p s z : Nat) (a : Bool) := z + 2*s ≤ 2*m + bonus p s a

def afterMain (m s : Nat) (o : Op) := if o = .reset then m else s

def afterSide (m s d : Nat) (yes : Bool) (o : Op) :=
  if o = .reset then m else if yes then min s (d-1) else s

def higher (l : Loc) (s : Nat) : Bool :=
  match l with
  | .digit _ h _ _ => decide (h < s)
  | _ => false

inductive Good : Loc → Nat → Nat → Prop
  | row {r a s z} (live : Live T r) (hs : s ≤ m)
      (bound : credit m (assign A r live).column s z a) : Good (.row r a) s z
  | digit {r h a f s z} (live : Live T r) (hs : s ≤ m)
      (bound : credit m (assign A r live).column s z a)
      (position : h ≤ (assign A r live).column)
      (frozen : f = decide (s < h)) : Good (.digit r h a f) s z
  | halt {s z} (bound : z ≤ 2*m) : Good .halt s z

structure State where
  loc : Loc
  control : Nat
  charge : Nat
  good : Good A loc control charge

theorem State.cap (x : State A) : x.charge ≤ 2*m+1 := by
  obtain ⟨l,s,z,g⟩ := x
  cases g with
  | @row r a s z live _ bound =>
    unfold credit at bound
    have := bonus_le (assign A r live).column s a
    dsimp
    omega
  | @digit r h a f s z live _ bound _ _ =>
    unfold credit at bound
    have := bonus_le (assign A r live).column s a
    dsimp
    omega
  | halt h =>
    dsimp
    omega

theorem State.length (x : State A) {r a} (atRow : x.loc = .row r a)
    (len : decoration A r = .length) : x.charge + T.len r ≤ 3*m+1 := by
  obtain ⟨l,s,z,g⟩ := x
  dsimp at atRow
  subst l
  obtain ⟨live,_,bound⟩ := g
  rw [decoration_at A live] at len
  have short := (assign A r live).length_short len
  have b := bonus_le (assign A r live).column s a
  unfold credit at bound
  dsimp
  omega

theorem test_column {r p e} (hr : Live T r) (ht : decoration A r = .test p e) :
    (assign A r hr).column = p := by
  rw [decoration_at A hr] at ht
  exact ((assign A r hr).test_data ht).1

theorem main_assignment {r p e} (hr : Live T r) (ht : decoration A r = .test p e) :
    ∃ (hn : Live T (r ++ [e]))
      (h : (assign A r hr).choice = .test (assign A r hr).column e),
      assign A (r ++ [e]) hn = (assign A r hr).tail h := by
  have raw := (decoration_at A hr).symm.trans ht
  obtain ⟨hp,_,_,hv,hcont,_⟩ := (assign A r hr).test_data raw
  have hn := Live.next hr hv hcont
  have h : (assign A r hr).choice = .test (assign A r hr).column e := by simpa [hp] using raw
  refine ⟨hn,h,?_⟩
  simpa only [h,dite_true] using assign_append A hr hn

theorem side_assignment {r p e h y} (hr : Live T r) (ht : decoration A r = .test p e)
    (hl : h ≤ p) (hn : Live T (r ++ [⟨y,h⟩])) :
    assign A (r ++ [⟨y,h⟩]) hn = leastPlan A _ hn := by
  have ne : (assign A r hr).choice ≠ .test (assign A r hr).column ⟨y,h⟩ := by
    intro he
    have hmain := (decoration_at A hr).symm.trans ht
    have eq := (Choice.test.inj (hmain.symm.trans he)).2
    have slot := congrArg Mark.slot eq
    have fit := (decoration_legal A r hr p e ht).1
    dsimp at slot
    omega
  simpa only [dite_eq_right ne] using assign_append A hr hn

theorem main_credit {s z h p : Nat} {last f a u : Bool} {exc : Prop} {o : Op}
    (le : h ≤ p) (atLast : last = decide (h = p))
    (hf : f = decide (s < h))
    (move : Main last exc a f (decide (h < s)) u o)
    (creditBefore : credit m p s z a) :
    credit m p (afterMain m s o) (o.act z) u := by
  cases move with
  | skip _ => simpa [afterMain,Op.act] using creditBefore
  | pay hnotf hlo src =>
    have hsh : s = h := by
      have l : ¬ h < s := of_decide_eq_false hlo
      have r : ¬ s < h := of_decide_eq_false (hf.symm.trans hnotf)
      omega
    subst h
    subst a
    by_cases hsp : s = p
    · simp [hsp] at atLast
      subst last
      simp [credit,bonus,hsp,Op.act,afterMain] at creditBefore ⊢
      omega
    · simp [hsp] at atLast
      subst last
      have lt : s < p := by omega
      simp [credit,bonus,hsp,lt,Op.act,afterMain] at creditBefore ⊢
      omega
  | reset => simp [credit,afterMain,Op.act]

theorem more_frozen {s h : Nat} {f a u : Bool} {o : Op}
    (hf : f = decide (s < h))
    (move : Main false False a f (decide (h < s)) u o) :
    (f || !(decide (h < s))) = decide (afterMain m s o < h+1) := by
  have plain : (decide (s < h) || !decide (h < s)) = decide (s < h+1) := by
    by_cases hlt : h < s
    · simp [hlt,show ¬ s < h by omega,show ¬ s < h+1 by omega]
    · simp [hlt,show s < h+1 by omega]
  cases move with
  | skip _ => simpa [hf,afterMain] using plain
  | pay _ _ _ => simpa [hf,afterMain] using plain
  | reset hbad _ => cases hbad

theorem side_credit {r : Addr} {s z h p d : Nat} {y f a : Bool} {o : Op}
    (le : h ≤ p) (hs : s ≤ m) (hf : f = decide (s < h))
    (move : Side a f (decide (h < s)) y o)
    (eff : Effective T r ⟨y,h⟩ d) (before : credit m p s z a) :
    afterSide m s d y o ≤ m ∧ o.act z + 2*afterSide m s d y o ≤ 2*m := by
  cases move with
  | pay _ bet =>
    have hb := effective_bound eff
    dsimp at hb
    have hh := of_decide_eq_true bet
    have b := bonus_le p s a
    have less : d-1 < s := by omega
    simp [afterSide,Op.act,Nat.min_eq_right (Nat.le_of_lt less)]
    unfold credit at before
    omega
  | reset _ => simp [afterSide,Op.act]
  | skip froze ha y =>
    have hh := of_decide_eq_true (hf.symm.trans froze)
    have hsp : s < p := by omega
    have zero : bonus p s a = 0 := by simp [bonus,ha,hsp,show s ≠ p by omega]
    have m1 : min s (d-1) ≤ s := Nat.min_le_left _ _
    unfold credit at before
    rw [zero] at before
    cases y <;> simp [afterSide,Op.act] <;> omega

theorem side_valid {r p e h a f y s o} (hr : Live T r) (ht : decoration A r = .test p e)
    (le : h ≤ p) (hf : f = decide (s < h))
    (move : Side a f (decide (h < s)) y o) : Valid T r ⟨y,h⟩ := by
  obtain ⟨hp,hv,_⟩ := decoration_legal A r hr p e ht
  refine ⟨by have := hv.1; dsimp; omega,?_⟩
  intro hn
  cases move with
  | pay _ _ => cases hn
  | reset froze =>
    have := of_decide_eq_true (hf.symm.trans froze)
    dsimp
    omega
  | skip froze _ _ =>
    have := of_decide_eq_true (hf.symm.trans froze)
    dsimp
    omega

end Cost.Upper
