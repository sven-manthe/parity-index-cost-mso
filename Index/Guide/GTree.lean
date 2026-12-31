import Index.Guide.GWord

/-! Guess one response row per node. A successor state remembers
the incoming observer edge, so its priority can be read from that
edge and the root can have a separate unique initial state. -/
namespace Index.Guide.Response
open Factor

variable {l : Nat} (Y : Aut l) (D : Observer (letters Y).elems.length)

abbrev Edge := Option (D.Q × (letters Y).Id)

def edges : Listing (Edge Y D) := .option (.prod D.states.get (.fin _))

def code (e : Edge Y D) : (edges Y D).Id :=
  letI := D.eq
  (edges Y D).code e

@[simp] theorem read_code (e : Edge Y D) :
    (edges Y D).read (code Y D e) = e := by
  letI := D.eq
  exact Listing.read_code _ _

def current (i : (edges Y D).Id) : D.Q :=
  match (edges Y D).read i with
  | none => D.start
  | some (q,w) => D.step q w

def priority (i : (edges Y D).Id) : Nat :=
  match (edges Y D).read i with
  | none => 0
  | some (q,w) => D.priority q w

def child (i : (edges Y D).Id) (a : Fin l) (f : Row Y) (d : Bool) : (edges Y D).Id :=
  code Y D (some (current Y D i, encode Y a f d))

def tree : Aut l where
  states := (edges Y D).elems.length
  initial q := decide (q = code Y D none)
  priority := priority Y D
  delta a q x y := (rows Y).elems.any fun f =>
    decide (x = child Y D q a f false) && decide (y = child Y D q a f true)

def root : (tree Y D).Q := code Y D none

theorem initial (q : (tree Y D).Q) : (tree Y D).initial q = true ↔ q = root Y D :=
  by simp [tree,root]

theorem delta (a : Fin l) (q x y : (tree Y D).Q) :
    (tree Y D).delta a q x y = true ↔
      ∃ f, x = child Y D q a f false ∧ y = child Y D q a f true := by
  simp [tree, List.any_eq_true, (rows Y).covers]

def Follows (t : InputTree l) (f : Addr → Row Y) (α : (tree Y D).Assignment) : Prop :=
  α [] = root Y D ∧ ∀ u d, α (u++[d]) = child Y D (α u) (t u) (f u) d

variable {Y D} {t : InputTree l} {f : Addr → Row Y} {α : (tree Y D).Assignment}

theorem follows_iff : (tree Y D).Legal t α ↔ ∃ f, Follows Y D t f α := by
  constructor
  · rintro ⟨start, next⟩
    obtain ⟨g, hg⟩ := Classical.axiomOfChoice
      (fun u => (delta Y D _ _ _ _).mp (next u))
    exact ⟨g, (initial Y D _).mp start, fun u d => by
      cases d
      · exact (hg u).1
      · exact (hg u).2⟩
  · rintro ⟨g,start,next⟩
    exact ⟨(initial Y D _).mpr start, fun u =>
      (delta Y D _ _ _ _).mpr ⟨g u,next u false,next u true⟩⟩

private def run (Y : Aut l) (D : Observer (letters Y).elems.length)
    (t : InputTree l) (f : Addr → Row Y) : Addr → (tree Y D).Q
  | [] => root Y D
  | d :: u => child Y D (run Y D t f u) (t u.reverse) (f u.reverse) d

theorem exists_follows (Y : Aut l) (D : Observer (letters Y).elems.length)
    (t : InputTree l) (f : Addr → Row Y) : ∃ α, Follows Y D t f α := by
  refine ⟨fun u => run Y D t f u.reverse, rfl, ?_⟩
  intro u d
  simp [List.reverse_append, run]; rfl

theorem Follows.state (h : Follows Y D t f α) (δ : Word.Ray) (n : Nat) :
    current Y D (α (Odd.pref δ n)) = D.state (stream Y t f δ) n := by
  induction n with
  | zero =>
    change current Y D (α []) = D.start
    rw [h.1]
    simp [root,current]
  | succ n ih =>
    rw [Odd.pref_succ, h.2, Observer.state]
    unfold child
    rw [ih]
    simp [current,stream]

theorem Follows.priority (h : Follows Y D t f α) (δ : Word.Ray) (n : Nat) :
    (tree Y D).priority (α (Odd.pref δ (n+1))) =
      D.priority (D.state (stream Y t f δ) n) (stream Y t f δ n) := by
  rw [Odd.pref_succ,h.2]
  unfold child
  rw [h.state]
  simp [tree, Response.priority, stream]

private theorem offset (p q : Nat → Nat) (same : ∀ i, p (i+1) = q i) :
    MaxEven p ↔ MaxEven q := by
  constructor
  · rintro ⟨e,even,recurs,n,hu⟩
    refine ⟨e,even,?_,n,?_⟩
    · intro m
      obtain ⟨j,hj,hp⟩ := recurs (m+1)
      cases j with
      | zero => omega
      | succ j => exact ⟨j,by omega,(same j).symm.trans hp⟩
    · intro i hi
      rw [← same]
      exact hu _ (by omega)
  · rintro ⟨e,even,recurs,n,hu⟩
    refine ⟨e,even,?_,n+1,?_⟩
    · intro m
      obtain ⟨i,hi,hq⟩ := recurs m
      exact ⟨i+1,by omega,(same i).trans hq⟩
    · rintro (_|i) hi
      · omega
      · rw [same]
        exact hu _ (by omega)

theorem Follows.accepting (h : Follows Y D t f α) :
    (tree Y D).Accepting t α ↔ ∀ δ,
      MaxEven (fun i => D.priority (D.state (stream Y t f δ) i) (stream Y t f δ i)) := by
  have good := follows_iff.mpr ⟨f,h⟩
  exact ⟨fun a δ => (offset _ _ (h.priority δ)).mp (a.2 δ),
    fun a => ⟨good,fun δ => (offset _ _ (h.priority δ)).mpr (a δ)⟩⟩

end Index.Guide.Response
