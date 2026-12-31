import Cost.DomainEncoding

/-! Forward image under an encoding by two-hole contexts. A state
is a finite pending output, a generator vertex for equality, or a call
of the source automaton. Calls unfold one frame in the same step. -/
namespace Index.Domain.Encoding
open Factor
open Cost.Prefix (inhabitedTree inhabitedTree_iff)
open Cost.Prefix.Deactivate (Generator)
variable {k l n : Nat}

namespace Image

private def genEq (G H : Generator l n) : Decidable (G = H) :=
  letI : DecidableEq (Bool → Fin n) := Listing.decFunc .bool
  letI : DecidableEq (Fin n → Bool → Fin n) := Listing.decFunc (.fin _)
  letI : DecidableEq (Fin n → Fin l) := Listing.decFunc (.fin _)
  decidable_of_iff (G.start = H.start ∧ G.next = H.next ∧ G.label = H.label)
    (by cases G; cases H; simp)

private def asPair (S : Fixed l) : Σ n, Generator l n := ⟨S.size,S.gen⟩

instance fixedEq : DecidableEq (Fixed l) :=
  letI : ∀ i, DecidableEq (Generator l i) := fun _ => genEq
  fun S T => decidable_of_iff (asPair S = asPair T)
    ⟨fun h => congrArg (fun p => Fixed.mk p.1 p.2) h,congrArg asPair⟩

abbrev Ref (l : Nat) := Σ S : Fixed l, Fin S.size

inductive Cmd (l n : Nat)
  | call (q : Fin n)
  | fixed (z : Ref l)
  | branch (a : Fin l) (x y : Cmd l n)
  deriving DecidableEq

def beginAt (S : Fixed l) : Cmd l n := .fixed ⟨S,S.gen.start⟩
def layer (L : Layer l) (p : Cmd l n) :=
  if L.dir then Cmd.branch L.label (beginAt L.side) p
  else .branch L.label p (beginAt L.side)
def stem (s : Stem l) (p : Cmd l n) := s.foldr layer p
def fork (F : Frame l) (p : Bool → Cmd l n) :=
  stem F.stem (.branch F.label (stem (F.arm false) (p (false != F.swap)))
    (stem (F.arm true) (p (true != F.swap))))

def entries (P : Cmd l n) : List (Cmd l n) :=
  match P with
  | .call q => [.call q]
  | .fixed ⟨S,_⟩ => (List.finRange S.size).map fun i => .fixed ⟨S,i⟩
  | .branch a x y => .branch a x y :: (entries x ++ entries y)

def opens (p : Cmd l n) (a : Fin l) (x y : Cmd l n) : Bool :=
  match p with
  | .call _ => false
  | .fixed ⟨S,i⟩ => decide (a = S.gen.label i ∧
      x = .fixed ⟨S,S.gen.next i false⟩ ∧ y = .fixed ⟨S,S.gen.next i true⟩)
  | .branch b u v => decide (a = b ∧ x = u ∧ y = v)

variable (M : Map k l) (A : Aut k)

def stop (a : Fin k) : Option (Fixed l) :=
  match M.stop with
  | none => none
  | some (z,S) => if a = z then some S else none

def constant (z : Fin k) : Generator k 1 := ⟨0,fun _ _ => 0,fun _ => z⟩

def padTest (q : A.Q) (z : Fin k) :=
  inhabitedTree (meet (fromState A q) (constant z).aut)

theorem padTest_iff (q : A.Q) (z : Fin k) :
    padTest A q z ↔ (fromState A q).accepts (fun _ => z) := by
  simp only [padTest,inhabitedTree_iff,meet_iff,Generator.singleton]
  exact ⟨fun ⟨_,h,e⟩ => by subst_vars; exact h,fun h => ⟨_,h,rfl⟩⟩

abbrev Move := Fin k × (Bool → A.Q)

def choices (A : Aut k) := (Listing.fin k).prod (Listing.bool.func (Listing.fin A.states))

def enabled (q : A.Q) (m : Move A) :=
  match stop M m.1 with
  | none => A.delta m.1 q (m.2 false) (m.2 true)
  | some _ => padTest A q m.1

def unroll (m : Move A) : Cmd l A.states :=
  match stop M m.1 with
  | none => fork (M.frame m.1) (fun d => .call (m.2 d))
  | some S => beginAt S

abbrev State (l : Nat) (A : Aut k) := Cmd l A.states

def start (q : A.Q) : State l A := stem M.access (.call q)

def states :=
  ((List.finRange A.states).flatMap fun q => entries (start M A q)) ++
    ((choices A).elems.flatMap fun m => entries (unroll M A m))

def Step (p : State l A) (a : Fin l) (x y : State l A) : Bool :=
  match p with
  | .call q => (choices A).elems.any fun m =>
      enabled M A q m && opens (unroll M A m) a x y
  | p => opens p a x y

def color : State l A → Nat
  | .call q => A.priority q
  | _ => 0

def read (q : Fin (states M A).length) := (states M A).get q

theorem call_iff (q : A.Q) (a : Fin l) (x y : State l A) :
    Step M A (.call q) a x y ↔
      ∃ m, enabled M A q m ∧ opens (unroll M A m) a x y := by
  rw [Step,List.any_eq_true]
  simp only [Bool.and_eq_true]
  exact exists_congr fun m => and_iff_right ((choices A).covers m)

private theorem listed (p : Cmd l n) : p ∈ entries p := by
  match p with
  | .call _ | .branch .. => simp [entries]
  | .fixed ⟨S,i⟩ => exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

private theorem next_mem {p t x y : Cmd l n} {a : Fin l}
    (mem : p ∈ entries t) (h : opens p a x y) :
    x ∈ entries t ∧ y ∈ entries t := by
  induction t with
  | call q =>
    simp [entries] at mem
    subst p
    contradiction
  | fixed z =>
    obtain ⟨S,_⟩ := z
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    simp only [opens,decide_eq_true_eq] at h
    obtain ⟨_,rfl,rfl⟩ := h
    exact ⟨List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩,
      List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩
  | branch b u v ih jh =>
    simp only [entries,List.mem_cons,List.mem_append] at mem ⊢
    rcases mem with rfl|left|right
    · simp only [opens,decide_eq_true_eq] at h
      obtain ⟨_,rfl,rfl⟩ := h
      exact ⟨.inr (.inl (listed _)),.inr (.inr (listed _))⟩
    · exact ⟨.inr (.inl (ih left).1),.inr (.inl (ih left).2)⟩
    · exact ⟨.inr (.inr (jh right).1),.inr (.inr (jh right).2)⟩

def initial (p : State l A) := (List.finRange A.states).any fun q =>
  A.initial q && decide (p = start M A q)

theorem initial_iff (p : State l A) :
    initial M A p ↔ ∃ q, A.initial q ∧ p = start M A q := by
  simp [initial,List.mem_finRange]

theorem init_mem {p : State l A} (h : initial M A p) : p ∈ states M A := by
  obtain ⟨q,_,rfl⟩ := (initial_iff ..).mp h
  exact List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨q,List.mem_finRange _,listed _⟩))

theorem step_mem {p x y : State l A} {a : Fin l}
    (mem : p ∈ states M A) (h : Step M A p a x y) :
    x ∈ states M A ∧ y ∈ states M A := by
  have preserve (h : opens p a x y) : x ∈ states M A ∧ y ∈ states M A := by
    simp only [states,List.mem_append,List.mem_flatMap] at mem ⊢
    rcases mem with ⟨q,hq,i⟩|⟨m,hm,i⟩
    · exact ⟨.inl ⟨q,hq,(next_mem i h).1⟩,.inl ⟨q,hq,(next_mem i h).2⟩⟩
    · exact ⟨.inr ⟨m,hm,(next_mem i h).1⟩,.inr ⟨m,hm,(next_mem i h).2⟩⟩
  cases p with
  | call q =>
    obtain ⟨m,_,e⟩ := (call_iff ..).mp h
    obtain ⟨i,j⟩ := next_mem (listed _) e
    simp only [states,List.mem_append,List.mem_flatMap]
    exact ⟨.inr ⟨m,(choices A).covers _,i⟩,.inr ⟨m,(choices A).covers _,j⟩⟩
  | _ => exact preserve h
end Image

open Image in
def image (M : Map k l) (A : Aut k) : Aut l where
  states := (states M A).length
  initial q := initial M A (read M A q)
  priority q := color A (read M A q)
  delta a q x y := Step M A (read M A q) a (read M A x) (read M A y)

end Index.Domain.Encoding
