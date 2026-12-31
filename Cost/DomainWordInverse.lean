import Cost.DomainWordFragment

/-! Inverse image of a tree language under a word context code.
At entry, guess a state whose priority is the maximum of the coming
segment. Verify this guess together with the whole segment. Thus the
word machine uses only priorities of the supplied tree automaton. -/
namespace Index.Domain.Encoding.WordCode.Code
open Factor
variable {k l : Nat} (C : Code k l) (P : Aut l)

private def records : Listing (Bool × P.Q × P.Q) :=
  Listing.bool.prod ((Listing.fin P.states).prod (.fin _))

private def transition (a : Fin k) (x y : Bool × P.Q × P.Q) :=
  !y.1 && Fragment.test P (C.segment x.1 a) x.2.1 y.2.1 (P.priority x.2.2)

def inverse : Machine k where
  states := (records P).elems.length
  initial q := ((records P).read q).1 && P.initial ((records P).read q).2.1
  priority q := P.priority ((records P).read q).2.2
  delta a q r := C.transition P a ((records P).read q) ((records P).read r)

theorem inverse_inside {a width : Nat} (h : P.inside a width) :
    (C.inverse P).inside a width := fun _ => h _

private def Routed (w : Stream k) :=
  ∃ q z : Nat → P.Q, P.initial (q 0) ∧
    (∀ n, ∃ p, Fragment.Valid P (C.pieces w n) (q n) (q (n+1)) (P.priority (z n)) p) ∧
    MaxEven (fun i => P.priority (z i))

private theorem inverse_routed (w : Stream k) :
    (C.inverse P).accepts w ↔ C.Routed P w := by
  constructor
  · rintro ⟨ρ,i,steps,par⟩
    let x n := (records P).read (ρ n)
    have init : (x 0).1 = true ∧ P.initial (x 0).2.1 := Bool.and_eq_true_iff.mp i
    have leg (n) : (x (n+1)).1 = false ∧
        ∃ p, Fragment.Valid P (C.segment (x n).1 (w n)) (x n).2.1 (x (n+1)).2.1
          (P.priority (x n).2.2) p := by
      have h : C.transition P (w n) (x n) (x (n+1)) := steps n
      rwa [transition,Bool.and_eq_true,Bool.not_eq_true',Fragment.test_iff] at h
    have flag (n) : (x n).1 = decide (n = 0) := by
      cases n with
      | zero => exact init.1
      | succ n => exact (leg n).1
    refine ⟨fun n => (x n).2.1,fun n => (x n).2.2,init.2,fun n => ?_,par⟩
    have h := (leg n).2
    rw [flag] at h
    exact h
  · rintro ⟨q,z,i,steps,par⟩
    let x (n : Nat) := (decide (n = 0),q n,z n)
    refine ⟨fun n => (records P).code (x n),?_,?_,?_⟩
    · simp [inverse,x,i]
    · intro n
      simp only [inverse,Listing.read_code,transition,Bool.and_eq_true,Bool.not_eq_true',x]
      exact ⟨rfl,(Fragment.test_iff ..).mpr (steps n)⟩
    · simpa only [inverse,Listing.read_code,x] using par

private theorem flatten (w : Stream k) (h : C.Routed P w) :
    P.accepts (C.encode w) := by
  obtain ⟨q,z,init,fragments,par⟩ := h
  obtain ⟨p,valid⟩ := Classical.axiomOfChoice fragments
  let B := C.blocks w
  let r := B.join p
  have entry (n) : r (B.start n) = q n := (B.root p n).trans (valid n).1
  have along (n j) (lt : j < B.len n) : r (B.start n+j) = p n j := B.slice p n j lt
  have exit (n j) (lt : j < B.len n) : r (B.start n+j+1) = p n (j+1) := by
    rw [Nat.add_assoc]
    by_cases next : j+1 < B.len n
    · exact along n _ next
    · rw [show j+1 = B.len n by omega]
      have eq : B.start n + B.len n = B.start (n+1) := rfl
      rw [eq,entry]
      exact (valid n).2.1.symm
  have step (n j) (lt : j < B.len n) :
      Count.Step P (r (B.start n+j)) (C.trace w (B.start n+j)) (r (B.start n+j+1)) ∧
      P.priority (r (B.start n+j)) ≤ P.priority (z n) := by
    rw [along _ _ lt,exit _ _ lt,show C.trace w (B.start n+j) = _ from C.slice w n j lt]
    exact (valid n).2.2.1 j lt
  refine (accepts_roll_iff ..).mpr ⟨r,?_,?_,?_⟩
  · rw [show r 0 = q 0 from entry 0]
    exact init
  · intro i
    obtain ⟨n,j,hj,rfl⟩ := B.split i
    exact (step n j hj).1
  · refine (B.max_iff _ _ (fun n j lt => (step n j lt).2) ?_).mpr par
    intro n
    obtain ⟨j,hj,hit⟩ := (valid n).2.2.2
    exact ⟨j,hj,by rw [along n j hj,hit]⟩

private theorem restrict (w : Stream k) (h : P.accepts (C.encode w)) :
    C.Routed P w := by
  obtain ⟨r,init,step,par⟩ := (accepts_roll_iff ..).mp h
  let B := C.blocks w
  let p n j := r (B.start n+j)
  obtain ⟨z,peak⟩ := Classical.axiomOfChoice
    (fun n => Fragment.greatest P (p n) (B.len n) (B.pos n))
  refine ⟨fun n => r (B.start n),z,init,fun n => ?_,?_⟩
  · refine ⟨p n,rfl,rfl,?_,(peak n).2⟩
    intro i hi
    have leg := step (B.start n+i)
    rw [show C.trace w (B.start n+i) = _ from C.slice w n i hi] at leg
    exact ⟨leg,(peak n).1 i hi⟩
  · exact (B.max_iff _ _ (fun n => (peak n).1) (fun n => (peak n).2)).mp par

theorem inverse_iff (w : Stream k) :
    (C.inverse P).accepts w ↔ P.accepts (C.encode w) :=
  (C.inverse_routed P w).trans ⟨C.flatten P w,C.restrict P w⟩

end Index.Domain.Encoding.WordCode.Code
