import Cost.DomainWordBlocks

/-! The word instance of the context coding lemma in Appendix B.
The one-off access stem is included in the first block. The repeated
stems are nonempty and may depend on the input letter. -/
namespace Index.Domain.Encoding.WordCode
open Factor
variable {k l : Nat}

abbrev Stream (k : Nat) := Nat → Fin k

structure Machine (k : Nat) where
  states : Nat
  initial : Fin states → Bool
  priority : Fin states → Nat
  delta : Fin k → Fin states → Fin states → Bool

namespace Machine
variable (A : Machine k)
abbrev Q := Fin A.states

def accepts (w : Stream k) :=
  ∃ q : Nat → A.Q, A.initial (q 0) ∧ (∀ i, A.delta (w i) (q i) (q (i+1))) ∧
    MaxEven (fun i => A.priority (q i))

def inside (a width : Nat) := ∀ q, a ≤ A.priority q ∧ A.priority q ≤ a+width
end Machine

structure Code (k l : Nat) where
  access : Stem l
  context : Fin k → Stem l
  positive : ∀ a, 0 < (context a).length

def layer (x : Layer l) : Count.Layer l := ⟨x.label,x.dir,x.side.tree⟩

namespace Code
variable (C : Code k l)

def segment (first : Bool) (x : Fin k) : Stem l :=
  if first then C.access ++ C.context x else C.context x

theorem positive_length (first : Bool) (x : Fin k) : 0 < (C.segment first x).length := by
  have := C.positive x
  cases first <;> simp only [segment,ite_true,Bool.false_eq_true,ite_false,List.length_append] <;> omega

def pieces (w : Stream k) (n : Nat) := C.segment (decide (n = 0)) (w n)
def blocks (w : Stream k) : Blocks :=
  ⟨fun n => (C.pieces w n).length,fun _ => C.positive_length _ _⟩

def trace (w : Stream k) (i : Nat) : Count.Layer l :=
  let v := (C.blocks w).posAt i
  layer ((C.pieces w v.1).get ⟨v.2,(C.blocks w).posAt_lt i⟩)

def encode (w : Stream k) := Count.roll (C.trace w)

theorem slice (w : Stream k) (n j : Nat) (lt : j < (C.pieces w n).length) :
    C.trace w ((C.blocks w).start n+j) = layer ((C.pieces w n).get ⟨j,lt⟩) := by
  have e := (C.blocks w).posAt_slice n j lt
  have read (x : Nat × Nat) (ok : x.2 < (C.pieces w x.1).length) (h : x = (n,j)) :
      layer ((C.pieces w x.1).get ⟨x.2,ok⟩) = layer ((C.pieces w n).get ⟨j,lt⟩) := by
    subst x; rfl
  exact read _ ((C.blocks w).posAt_lt _) e

/-- This recursive specification uses the same stem filling operation
as the two-hole tree encoding. -/
def Expands (w : Stream k) (t : InputTree l) :=
  ∃ g : Nat → InputTree l, t = fill C.access (g 0) ∧
    ∀ n, g n = fill (C.context (w n)) (g (n+1))

theorem fill_roll (f : Nat → Count.Layer l) (s : Stem l)
    (exactAt : ∀ i (h : i < s.length), f i = layer (s.get ⟨i,h⟩)) :
    Count.roll f = fill s (Count.roll (Count.drop f s.length)) := by
  induction s generalizing f with
  | nil => rw [List.length_nil,Count.drop_zero]; rfl
  | cons x s ih =>
    have root : f 0 = layer x := exactAt 0 (by simp)
    have tail := ih (Count.drop f 1) (fun i hi => by
      change f (1+i) = _
      rw [Nat.add_comm]
      exact exactAt (i+1) (by simp [hi]))
    rw [Count.drop_drop,Nat.add_comm 1] at tail
    change Count.roll f = x.fill (fill s (Count.roll (Count.drop f (s.length+1))))
    rw [← tail]
    funext u
    rcases u with _|⟨_|_,v⟩ <;> cases h : x.dir <;>
      simp [Layer.fill,Count.roll,root,layer,h,graft]

theorem expands (w : Stream k) : C.Expands w (C.encode w) := by
  let B := C.blocks w
  let f (n) := Count.roll (Count.drop (C.trace w) (B.start n))
  have pieceEq (n) : f n = fill (C.pieces w n) (f (n+1)) := by
    have e := fill_roll (Count.drop (C.trace w) (B.start n)) (C.pieces w n) (C.slice w n)
    rw [Count.drop_drop] at e
    exact e
  let g (n) := fill (C.context (w n)) (f (n+1))
  have tail (n) : f (n+1) = g (n+1) := by
    simpa [pieces,segment,g] using pieceEq (n+1)
  refine ⟨g,?_,fun n => congrArg (fill _) (tail n)⟩
  have eq : f 0 = C.encode w := by simp [f,B,Blocks.start,encode]
  rw [← eq,pieceEq 0]
  simp [pieces,segment,g,fill,List.foldr_append]

private theorem fill_eq (s : Stem l) (t r : InputTree l) (u : Addr)
    (agree : ∀ v : Addr, v.length + s.length ≤ u.length → t v = r v) :
    fill s t u = fill s r u := by
  induction s generalizing u with
  | nil => exact agree _ (by simp)
  | cons x s ih =>
    have more (v : Addr) (e : u.length = v.length+1) : fill s t v = fill s r v :=
      ih v (fun z hz => agree _ (by simp; omega))
    change x.fill (fill s t) u = x.fill (fill s r) u
    rcases u with _|⟨_|_,v⟩ <;> cases h : x.dir <;>
      simp [Layer.fill,h,graft] <;> exact more _ rfl

theorem expands_iff (w : Stream k) (t : InputTree l) :
    C.Expands w t ↔ C.encode w = t := by
  constructor
  · rintro ⟨g,head,tail⟩
    obtain ⟨r,init,next⟩ := C.expands w
    have eq (m : Nat) (i : Nat) (u : Addr) (lt : u.length < m) : r i u = g i u := by
      induction m generalizing u i with
      | zero => omega
      | succ m ih =>
        rw [next i,tail i]
        exact fill_eq _ _ _ _ (fun v small => ih _ _ (by have := C.positive (w i); omega))
    rw [init,head,show r 0 = g 0 from funext fun u => eq (u.length+1) 0 u (by omega)]
  · rintro rfl; exact C.expands w

end Code

theorem accepts_roll_iff (A : Aut l) (f : Nat → Count.Layer l) :
    A.accepts (Count.roll f) ↔
      ∃ p : Nat → A.Q, A.initial (p 0) ∧
        (∀ i, Count.Step A (p i) (f i) (p (i+1))) ∧ MaxEven (fun i => A.priority (p i)) := by
  constructor
  · rintro ⟨ρ,h⟩
    let d := Count.dirs f
    refine ⟨fun i => ρ (Odd.pref d i),h.1.1,?_,h.2 d⟩
    intro i
    have e : Count.frames (Count.roll f) d i = f i := by
      unfold d Count.frames
      rw [Count.roll_label,Count.roll_side]; rfl
    rw [← e]
    exact Count.step_along A h d i
  · rintro ⟨p,h,s,a⟩
    exact (Count.root_iff ..).mpr ⟨_,h,Count.roll_run A f p s a⟩

end Index.Domain.Encoding.WordCode
