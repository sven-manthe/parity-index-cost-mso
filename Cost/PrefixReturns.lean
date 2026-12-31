import Cost.PrefixTally
import Cost.PrefixRealize

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l d : Nat} {A : Aut l} {V : Type}

/-- Edge choices on a finite path, with common states at all consecutive
cuts. Side subtrees are part of the edge choices. -/
structure PathChoice (A : Aut l) (visible : Fin l → V) (old : InputTree l)
    (δ : Word.Ray) (u v : Nat) (q q' : A.Q) where
  state : Nat → A.Q
  start : state u = q
  finish : state v = q'
  edge : ∀ i, u ≤ i → i < v → EdgeChoice A visible old δ i (state i) (state (i+1))

variable {visible : Fin l → V} {t : InputTree l} {δ : Word.Ray}
variable {u v w : Nat} {q q' q'' : A.Q}

def PathChoice.scoreAt (p : PathChoice A visible t δ u v q q') (hit : Fin l → Prop) (i : Nat) :=
  ∃ (lo : u ≤ i) (hi : i < v), (p.edge i lo hi).scores hit

def castEdge {i : Nat} {s z s' z' : A.Q}
    (a : EdgeChoice A visible t δ i s z) (h : s = s') (k : z = z') :
    EdgeChoice A visible t δ i s' z' := h ▸ k ▸ a

theorem castEdge_scores {i : Nat} {s z s' z' : A.Q}
    (a : EdgeChoice A visible t δ i s z) (h : s = s') (k : z = z') (hit : Fin l → Prop) :
    (castEdge a h k).scores hit = a.scores hit := by
  subst s'
  subst z'
  rfl

theorem transport_scores {i : Nat} {s z s' z' : A.Q}
    (a : EdgeChoice A visible t δ i s z) (h : s = s') (k : z = z') (hit : Fin l → Prop) :
    ((h ▸ k ▸ a : EdgeChoice A visible t δ i s' z')).scores hit = a.scores hit := by
  subst s'
  subst z'
  rfl

theorem PathChoice.append (left : PathChoice A visible t δ u v q q')
    (right : PathChoice A visible t δ v w q' q'') (uv : u ≤ v) (vw : v ≤ w) :
    ∃ all : PathChoice A visible t δ u w q q'',
      (∀ hit i, left.scoreAt hit i → all.scoreAt hit i) ∧
      (∀ hit i, right.scoreAt hit i → all.scoreAt hit i) ∧
      (∀ hit i, all.scoreAt hit i → left.scoreAt hit i ∨ right.scoreAt hit i) := by
  let s i := if i < v then left.state i else right.state i
  have special : s v = left.state v := by simp [s,right.start,left.finish]
  have atLeft (i : Nat) (lt : i < v) : s i = left.state i ∧ s (i+1) = left.state (i+1) := by
    refine ⟨by simp [s,lt],?_⟩
    by_cases next : i+1 < v
    · simp [s,next]
    · simpa only [show i+1 = v by omega] using special
  have atRight (i : Nat) (ge : v ≤ i) : s i = right.state i ∧ s (i+1) = right.state (i+1) := by
    simp [s,Nat.not_lt_of_ge ge,show ¬ i+1 < v by omega]
  let e (i : Nat) (lo : u ≤ i) (hi : i < w) : EdgeChoice A visible t δ i (s i) (s (i+1)) :=
    if h : i < v then (atLeft i h).1.symm ▸ (atLeft i h).2.symm ▸ left.edge i lo h
    else (atRight i (by omega)).1.symm ▸ (atRight i (by omega)).2.symm ▸ right.edge i (by omega) hi
  refine ⟨{
    state := s
    start := ?_
    finish := by simp [s,Nat.not_lt_of_ge vw,right.finish]
    edge := e
  },?_⟩
  · by_cases lt : u < v
    · simp [s,lt,left.start]
    · simpa only [show u=v by omega,special] using left.start
  · constructor
    · intro hit i hi
      obtain ⟨small,large,score⟩ := hi
      refine ⟨small,by omega,?_⟩
      change (e i small _).scores hit
      simp only [e,dite_eq_left large]
      rw [transport_scores]
      exact score
    · constructor
      · intro hit i hi
        obtain ⟨small,large,score⟩ := hi
        refine ⟨by omega,large,?_⟩
        change (e i _ large).scores hit
        simp only [e,dite_eq_right (Nat.not_lt_of_ge small)]
        rw [transport_scores]
        exact score
      · intro hit i h
        obtain ⟨lo,hi,score⟩ := h
        change (e i lo hi).scores hit at score
        by_cases small : i < v
        · apply Or.inl
          simp only [e,dite_eq_left small,transport_scores] at score
          exact ⟨lo,small,score⟩
        · apply Or.inr
          simp only [e,dite_eq_right small,transport_scores] at score
          exact ⟨by omega,hi,score⟩

/-- A color is absent at the root and present at all other cuts.
A group is delimited by occurrences of smaller colors. -/
def Group (color : Nat → Option (Fin d)) (c : Fin d) (u v : Nat) :=
  color u = some c ∧ color v = some c ∧
    ∀ j, u < j → j < v → ∀ e, color j = some e → c ≤ e

def Return (color : Nat → Option (Fin d)) (c : Fin d) (u v : Nat) :=
  u < v ∧ Group color c u v ∧ ∀ j, u < j → j < v → color j ≠ some c

namespace Group
variable {color : Nat → Option (Fin d)} {c : Fin d} {u v w : Nat}

theorem left (h : Group color c u w) (cv : color v = some c) (vw : v ≤ w) :
    Group color c u v := ⟨h.1,cv,fun j lo hi e he => h.2.2 j lo (by omega) e he⟩

theorem right (h : Group color c u w) (cv : color v = some c) (uv : u ≤ v) :
    Group color c v w := ⟨cv,h.2.1,fun j lo hi e he => h.2.2 j (by omega) hi e he⟩

end Group

namespace Return
variable {color : Nat → Option (Fin d)} {c : Fin d}

theorem end_unique {s a b : Nat} (x : Return color c s a) (y : Return color c s b) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (y.2.2 a x.1 lt x.2.1.2.1).elim
  · exact eq
  · exact (x.2.2 b y.1 gt y.2.1.2.1).elim

theorem start_unique {a b e : Nat} (x : Return color c a e) (y : Return color c b e) : a = b := by
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (x.2.2 b lt y.1 y.2.1.1).elim
  · exact eq
  · exact (y.2.2 a gt x.1 x.2.1.1).elim

end Return

def Loop (visible : Fin l → V) (t : InputTree l) (δ : Word.Ray) (u v : Nat)
    (q : A.Q) (hit : Fin l → Prop) :=
  ∃ p : PathChoice A visible t δ u v q q, ∃ i, p.scoreAt hit i

/-- The return absorption needed here is equality of the possible
scoring loops at matching endpoint states. -/
def Absorbs (visible : Fin l → V) (t : InputTree l) (δ : Word.Ray)
    (color : Nat → Option (Fin d)) (A : Aut l) (hit : Fin l → Prop) :=
  ∀ c u v w, Return color c u v → v ≤ w → Group color c u w →
    ∀ (q : A.Q), Loop visible t δ u v q hit ↔ Loop visible t δ u w q hit

def IsEvent (color : Nat → Option (Fin d)) (c : Fin d) (q : A.Q)
    (hit : Fin l → Prop) (v : Nat) (visible : Fin l → V) (t : InputTree l) (δ : Word.Ray) :=
  ∃ u, Return color c u v ∧ Loop visible t δ u v q hit

/-- Separation of marked event numbers, using the count in (u,v]. -/
def Sparse (a : Nat) (event mark : Nat → Prop) :=
  (∀ i, mark i → event i) ∧ ∀ u v, u < v → mark u → mark v → a ≤ tally event (u+1) (v+1)

/-- Every block of a events, regardless of preceding groups, contains a mark. -/
def Dense (a : Nat) (event mark : Nat → Prop) :=
  (∀ i, mark i → event i) ∧ ∀ u v, a ≤ tally event u v → ∃ j, u ≤ j ∧ j < v ∧ mark j

theorem Dense.two {a b c : Nat} {event mark : Nat → Prop}
    (dense : Dense a event mark) (ab : b ≤ c) (room : 2*a ≤ tally event b c) :
    ∃ u v, b ≤ u ∧ u < v ∧ v < c ∧ mark u ∧ mark v := by
  obtain ⟨k,bk,kc,half⟩ := tally_at ab (show a ≤ tally event b c by omega)
  have tail := tally_add event bk kc
  obtain ⟨u,bu,uk,mu⟩ := dense.2 b k (by omega)
  obtain ⟨v,kv,vc,mv⟩ := dense.2 k c (by omega)
  exact ⟨u,v,bu,by omega,vc,mu,mv⟩

/-- The first return must give an event; two marked events of this
type occur on the interval from beginning to end. -/
def Passing (visible : Fin l → V) (t : InputTree l) (δ : Word.Ray)
    (color : Nat → Option (Fin d)) (hit : Fin l → Prop) (mark : Fin d → A.Q → Nat → Prop)
    (state : Nat → A.Q) (u v : Nat) :=
  ∃ c, Group color c u v ∧ state u = state v ∧
    (∃ next ≤ v, Return color c u next ∧ Loop visible t δ u next (state u) hit) ∧
    ∃ a b, u < a ∧ a < b ∧ b ≤ v ∧ mark c (state u) a ∧ mark c (state u) b

end Cost.Prefix
