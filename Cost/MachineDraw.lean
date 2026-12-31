import Cost.MachineWindow

/-! Generating the annotated binary labels from a legal instruction
tree. The run of the verifier is prescribed at every node. -/
namespace Cost.Machine.Shape.Instruction
open Row Row.Binary Classical

variable {α : Type} [DecidableEq α] (T : Tree (α × Bool)) (X : Deco)
  (a : Addr → Bool)

def guess : Choice → Bool
  | .test _ e => e.yes
  | .length => false

noncomputable def draw (v : Node) : Ink :=
  (match v with | .row r => guess (X r) | _ => false,letter T X v)

noncomputable def viaTop (r : Addr) (h : Nat) :=
  match X r with
  | .length => none
  | .test p e => if h = e.slot then some (T.top r p) else none

noncomputable def expectedCell (r : Addr) (h : Nat) : State α :=
  match X r with
  | .length => .payment
  | .test p e =>
    if h ≤ p then .before e.yes (previous T X r)
    else if h ≤ e.slot then .waiting e.yes (T.top r p)
      (interval T r (previous T X r) p (decide (Exc T X r p e)) h)
    else .tail e.yes

noncomputable def predict : Node → State α
  | .row r => .branch (previous T X r)
  | .cell r h => expectedCell T X r h
  | .slot r h => .via (guess (X r)) (viaTop T X r h)
  | .mark r e => .branch (send T X r e)
  | _ => init

theorem at_slot (r : Addr) (h : Nat) (d : Bool) :
    next (predict T X (.slot r h)) (emit T a (.slot r h))
      (draw T X (.slot r h)) d = predict T X (child T (.slot r h) d) := by
  simp only [predict,emit,next,child]
  by_cases b : (decide (h = 0) && d) = true
  · have := Bool.and_eq_true_iff.mp b
    simp [of_decide_eq_true this.1,this.2,init]
  · have neg : (d && h == 0) = false := by simpa [Bool.and_comm] using b
    rw [ite_eq_right b,neg]
    cases test : X r with
    | length => simp [send,viaTop,test]
    | test p e =>
      obtain ⟨y,k⟩ := e
      cases d <;> cases y <;> simp [send,guess,viaTop,test]

variable {T X} {r : Addr} {h : Nat}

theorem cell_update (good : Legal T X) (live : Live T r) (inside : h < T.len r) (d : Bool) :
    next (predict T X (.cell r h)) (emit T a (.cell r h))
      (draw T X (.cell r h)) d = predict T X (child T (.cell r h) d) := by
  simp only [predict,emit,inside,↓reduceIte,draw,letter,next,child]
  cases test : X r with
  | length =>
    cases d <;> simp [expectedCell,viaTop,test,guess,main,side]
  | test p e =>
    have late := (good r live p e test).1
    rcases Nat.lt_trichotomy h p with lt|eq|gt
    · cases d <;>
        simp [expectedCell,viaTop,test,guess,main,side,lt,
          show h ≤ p by omega,show h+1 ≤ p by omega,show h ≠ e.slot by omega]
    · subst h
      cases d <;> simp [expectedCell,viaTop,test,guess,main,side,
        show p+1 ≤ e.slot by omega,show p ≠ e.slot by omega,initial]
    · rcases Nat.lt_trichotomy h e.slot with lt|eq|after
      · cases d <;> simp [expectedCell,viaTop,test,guess,main,side,
          show ¬h ≤ p by omega,show ¬h+1 ≤ p by omega,show ¬h < p by omega,
          show h ≠ p by omega,show h ≠ e.slot by omega,show h ≤ e.slot by omega,
          show h+1 ≤ e.slot by omega,more _ _ _ _ _ _ gt]
      · subst h
        cases d <;> simp [expectedCell,viaTop,test,guess,main,side,
          show ¬e.slot ≤ p by omega,show ¬e.slot+1 ≤ p by omega,show ¬e.slot < p by omega,
          show e.slot ≠ p by omega]
      · cases d <;> simp [expectedCell,viaTop,test,guess,main,side,
          show ¬h ≤ p by omega,show ¬h+1 ≤ p by omega,show ¬h < p by omega,
          show h ≠ p by omega,show h ≠ e.slot by omega,show ¬h ≤ e.slot by omega,
          show ¬h+1 ≤ e.slot by omega]

theorem update (good : Legal T X) (v : Node) (reach : reachable T v) (d : Bool) :
    next (predict T X v) (emit T a v) (draw T X v) d = predict T X (child T v d) := by
  cases v with
  | slot => exact at_slot ..
  | cell r h =>
    by_cases inside : h < T.len r
    · exact cell_update a good reach.1 inside d
    · simp [next,emit,inside,predict,child]
  | row r =>
    cases d <;> cases test : X r <;>
      simp [predict,draw,next,emit,letter,child,expectedCell,test,guess,State.prev]
  | mark r e =>
    by_cases stop : T.stop r e <;> cases d <;>
      simp [predict,next,emit,child,stop,previous_snoc]
  | _ => cases d <;> rfl

theorem turn_check (good : Legal T X) (live : Live T r) {p : Nat} {e : Mark}
    (test : X r = .test p e) :
    (interval T r (previous T X r) p (decide (Exc T X r p e)) e.slot).accept e.yes = true := by
  obtain ⟨y,k⟩ := e
  obtain ⟨_,lt,ok⟩ := (legal_iff T X).mp good r live p _ test
  rw [accept_iff _ _ _ _ _ _ _ lt,exc_iff _ _ _ _ _ _ _ lt]
  exact ⟨ok,rfl⟩

theorem cell_check (good : Legal T X) (live : Live T r) (le : h ≤ T.len r) :
    check (predict T X (.cell r h)) (emit T a (.cell r h))
      (draw T X (.cell r h)) = true := by
  simp only [predict,emit,draw,letter,expectedCell]
  cases test : X r with
  | length =>
    by_cases inside : h < T.len r <;> simp [inside,check,checkCell,endState]
  | test p e =>
    obtain ⟨lt,v,_⟩ := good r live p e test
    have := v.1
    by_cases inside : h < T.len r
    · rcases Nat.lt_trichotomy h p with early|eq|gt
      · simp [inside,early,show h ≤ p by omega,check,checkCell]
      · subst h; simp [inside,check,checkCell]
      · by_cases eq : h = e.slot
        · subst h
          simpa [inside,show ¬ e.slot ≤ p by omega,show ¬ e.slot < p by omega,
            show e.slot ≠ p by omega,check,checkCell] using turn_check good live test
        · by_cases late : h ≤ e.slot <;> simp [inside,show ¬ h ≤ p by omega,
            show ¬h < p by omega,show h ≠ p by omega,eq,late,check,checkCell]
    · simp [inside,show ¬ h ≤ p by omega,show ¬h ≤ e.slot by omega,check,endState]

theorem passes (good : Legal T X) (v : Node) (reach : reachable T v) :
    check (predict T X v) (emit T a v) (draw T X v) = true := by
  cases v with
  | cell => exact cell_check a good reach.1 reach.2
  | row r | slot r _ => cases test : X r <;> simp [check,predict,emit,draw,letter,test,guess]
  | _ => rfl

theorem complete (T : Tree (α × Bool)) (a : Addr → Bool) (X : Deco) (ok : Legal T X) :
    ∃ D, Accepts (encode T a) D ∧ ∀ u, (D u).2 = label T X u := by
  let D := fun u => draw T X (node T u)
  have run (u : Address) : state (encode T a) D u = predict T X (node T u) := by
    induction u using snoc_induction with
    | root => rfl
    | child u d ih =>
      rw [state_child,ih,child_eq]
      exact update a ok _ (reached T u) d
  refine ⟨D,fun u => ?_,fun _ => rfl⟩
  rw [run]
  exact passes a ok _ (reached T u)

end Cost.Machine.Shape.Instruction
