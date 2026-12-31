import Cost.DomainWordForward

/-! Recover the positions at which a forward run finishes one context
and guesses a new letter. Conversely, expand a word run into a spine. -/
namespace Index.Domain.Encoding.WordCode.Forward
open Factor
variable {k l : Nat} (C : Code k l) (A : Machine k)

private theorem current_eq {s : State C A} {x : Key A} {j : Nat}
    (eq : s.1 = x) (index : s.2.val = j) (lt : j < (path C A x).length) :
    current C A s = (path C A x).get ⟨j,lt⟩ := by
  subst x j
  rfl

variable {C A} {f : Nat → Count.Layer l} {p : Nat → State C A}

private theorem within (h : Valid C A p f) (i : Nat) (zero : (p i).2.val = 0)
    (j : Nat) (lt : j < (path C A (p i).1).length) :
    (p (i+j)).1 = (p i).1 ∧ (p (i+j)).2.val = j := by
  induction j with
  | zero => exact ⟨rfl,zero⟩
  | succ j ih =>
    have ⟨a,b⟩ := ih (by omega)
    have next := (h.2.1 (i+j)).1
    rw [Next,b,a,ite_eq_left lt] at next
    exact next

private theorem boundary (h : Valid C A p f) (i : Nat) (zero : (p i).2.val = 0) :
    let j := i+(path C A (p i).1).length
    (p j).1.1 = false ∧ (p j).2.val = 0 ∧ A.delta (p i).1.2.1 (p i).1.2.2 (p j).1.2.2 := by
  let m := (path C A (p i).1).length
  have pos : 0 < m := C.positive_length _ _
  have ⟨a,b⟩ := within h i zero (m-1) (by change m-1 < m; omega)
  have last := (h.2.1 (i+(m-1))).1
  rw [Next,b,a,show m-1+1 = m by omega,ite_eq_right (Nat.lt_irrefl m),
    show i+(m-1)+1 = i+m by omega] at last
  exact last

private def cuts (p : Nat → State C A) : Nat → Nat
  | 0 => 0
  | n+1 => cuts p n + (path C A (p (cuts p n)).1).length

theorem parse (h : Valid C A p f) :
    ∃ w, A.accepts w ∧ f = C.trace w := by
  let w (n) := (p (cuts p n)).1.2.1
  let q (n) := (p (cuts p n)).1.2.2
  have root (n) : (p (cuts p n)).1.1 = decide (n = 0) ∧ (p (cuts p n)).2.val = 0 := by
    induction n with
    | zero => exact ⟨h.1.1,h.1.2.1⟩
    | succ n ih =>
      have e := boundary h _ ih.2
      exact ⟨e.1,e.2.1⟩
  have words (n) : path C A (p (cuts p n)).1 = C.pieces w n := by
    unfold path Code.pieces
    rw [(root n).1]
  let B := C.blocks w
  have at_cut (n) : B.start n = cuts p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Blocks.start,ih,cuts,words]
      rfl
  have state (n j) (lt : j < B.len n) :
      (p (B.start n+j)).1 = (p (cuts p n)).1 ∧ (p (B.start n+j)).2.val = j := by
    rw [at_cut]
    apply within h _ (root n).2
    rw [words]; exact lt
  refine ⟨w,⟨q,h.1.2.2,fun n => (boundary h _ (root n).2).2.2,?_⟩,?_⟩
  · exact (B.repeat_iff _ _ (fun n j lt => congrArg (fun x : Key A => A.priority x.2.2)
      (state n j lt).1)).mp h.2.2
  · funext i
    obtain ⟨n,j,hj,rfl⟩ := B.split i
    obtain ⟨a,b⟩ := state n j hj
    have e := current_eq C A a b (by rw [words]; exact hj)
    simp only [List.get_eq_getElem,words] at e
    rw [(h.2.1 _).2,e]
    exact (C.slice w n j hj).symm

theorem simulate (w : Stream k) (run : A.accepts w) :
    ∃ p, Valid C A p (C.trace w) := by
  obtain ⟨q,init,step,par⟩ := run
  let B := C.blocks w
  let x (n) : Key A := (decide (n = 0),w n,q n)
  let p (i) : State C A :=
    ⟨x (B.posAt i).1,⟨(B.posAt i).2,B.posAt_lt i⟩⟩
  have state (n j) (lt : j < B.len n) : (p (B.start n+j)).1 = x n ∧
      (p (B.start n+j)).2.val = j := by
    change x (B.posAt (B.start n+j)).1 = x n ∧ (B.posAt (B.start n+j)).2 = j
    rw [B.posAt_slice n j lt]
    exact ⟨rfl,rfl⟩
  refine ⟨p,⟨rfl,rfl,init⟩,?_,?_⟩
  · intro i
    obtain ⟨n,j,hj,rfl⟩ := B.split i
    obtain ⟨a,b⟩ := state n j hj
    constructor
    · have eq : (path C A (x n)).length = B.len n := rfl
      rw [Next,b,a,eq,Nat.add_assoc]
      split
      next h => exact state n (j+1) h
      next h =>
        rw [show j+1 = B.len n by omega,show B.start n + B.len n = B.start (n+1) by rfl]
        have ⟨u,v⟩ := state (n+1) 0 (B.pos _)
        rw [Nat.add_zero] at u v
        exact ⟨by rw [u]; rfl,v,by rw [u]; exact step n⟩
    · rw [current_eq C A a b hj]
      exact C.slice w n j hj
  · refine (B.repeat_iff (fun i => A.priority (p i).1.2.2) (fun n => A.priority (q n)) ?_).mpr par
    intro n j hj
    rw [(state n j hj).1]

end Index.Domain.Encoding.WordCode.Forward
