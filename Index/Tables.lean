import Index.Statement
import Index.Reduction

/-! No internal algorithm parameters, games, cost semantics or bounds
occur in the public specifications. Both input and output are tables. -/
namespace Index.Table
open Round
variable {l : Nat}

def read (A : Table l) : Aut l where
  states := A.states
  initial q := decide (q ∈ A.initial)
  priority := A.priority.get
  delta a q x y := decide ((q,a,x,y) ∈ A.transitions)

private def triples (l n : Nat) :=
  (Listing.fin n).prod ((Listing.fin l).prod ((Listing.fin n).prod (.fin n)))

def write (A : Aut l) : Table l where
  states := A.states
  initial := (List.finRange _).filter A.initial
  priority := Vector.ofFn A.priority
  transitions := (triples l A.states).elems.filter
    (fun z => A.delta z.2.1 z.1 z.2.2.1 z.2.2.2)

@[simp] theorem read_write (A : Aut l) : (write A).read = A := by
  obtain ⟨n,I,p,T⟩ := A
  have i : (fun q => decide (q ∈ (List.finRange n).filter I)) = I := by
    funext q
    apply Bool.eq_iff_iff.mpr
    simp
  have v : (Vector.ofFn p).get = p := by
    funext q
    exact Vector.getElem_ofFn q.isLt
  have d : (fun a q x y => decide ((q,a,x,y) ∈ (triples l n).elems.filter
      (fun z => T z.2.1 z.1 z.2.2.1 z.2.2.2))) = T := by
    funext a q x y
    apply Bool.eq_iff_iff.mpr
    simp [Listing.covers]
  simp only [write,read,v]
  erw [i,d]

/-- Finiteness of the priority image converts pointwise final absence
of each greater priority to a uniform cutoff on the branch. -/
private theorem parity {n : Nat} (p : Fin n → Nat) (q : Nat → Fin n) :
    MaxEven (fun i => p (q i)) ↔
      ∃ d, (∀ b, ∃ i ≥ b, p (q i) = d) ∧ d % 2 = 0 ∧
        ∀ e, (∀ b, ∃ i ≥ b, p (q i) = e) → e ≤ d := by
  constructor
  · rintro ⟨d,even,o,b,le⟩
    refine ⟨d,o,even,fun e freq => ?_⟩
    obtain ⟨i,ge,rfl⟩ := freq b
    exact le _ ge
  · rintro ⟨d,o,even,greatest⟩
    refine ⟨d,even,o,?_⟩
    apply Classical.byContradiction
    intro no
    simp only [not_exists,Classical.not_forall] at no
    have hits : Often (fun i => ∃ a ∈ List.finRange n, q i = a ∧ ¬ p a ≤ d) := by
      intro b
      obtain ⟨i,ge,hi⟩ := no b
      exact ⟨i,ge,q i,List.mem_finRange _,rfl,hi⟩
    obtain ⟨a,_,oa⟩ := Selection.often_finite (p := fun a i => q i = a ∧ ¬ p a ≤ d) hits
    apply (oa 0).choose_spec.2.2
    apply greatest
    intro b
    obtain ⟨i,ge,hit,_⟩ := oa b
    exact ⟨i,ge,congrArg p hit⟩

@[simp] theorem accepts_iff (A : Table l) (t : List Bool → Fin l) :
    A.read.accepts t ↔ A.accepts t := by
  constructor
  · rintro ⟨q,⟨init,step⟩,fair⟩
    change List Bool → Fin A.states at q
    exact ⟨q,of_decide_eq_true init,fun a => of_decide_eq_true (step a),
      fun δ => (parity A.priority.get (fun i => q ((List.range i).map δ))).mp (fair δ)⟩
  · rintro ⟨q,init,step,fair⟩
    exact ⟨q,⟨decide_eq_true init,fun a => decide_eq_true (step a)⟩,
      fun δ => (parity A.priority.get (fun i => q ((List.range i).map δ))).mpr (fair δ)⟩

variable (X Y : Table l) (lo width : Nat)

theorem sep_read (B : Table l) :
    Separates X.read Y.read lo width B.read ↔ B.separates X Y lo width := by
  simp only [Separates,separates,accepts_iff]
  rfl

theorem eq_read (B : Table l) :
    Realizes X.read lo width B.read ↔ B.equivalentIn X lo width := by
  simp only [Realizes,equivalentIn,accepts_iff]
  rfl

theorem sep_exists :
    Separable X.read Y.read lo width ↔ ∃ B, separates B X Y lo width := by
  constructor
  · rintro ⟨B,h⟩
    exact ⟨write B,(sep_read ..).mp (by rwa [read_write])⟩
  · rintro ⟨B,h⟩
    exact ⟨B.read,(sep_read ..).mpr h⟩

private theorem eq_exists :
    HasIndex X.read lo width ↔ ∃ B, equivalentIn B X lo width := by
  constructor
  · rintro ⟨B,h⟩
    exact ⟨write B,(eq_read ..).mp (by rwa [read_write])⟩
  · rintro ⟨B,h⟩
    exact ⟨B.read,(eq_read ..).mpr h⟩


def separationTest : Bool := Algorithms.separationTest X.read Y.read lo width
def indexTest : Bool := Algorithms.indexTest X.read lo width
def separate : Option (Table l) := (Algorithms.separate X.read Y.read lo width).map write
def reindex : Option (Table l) := (Algorithms.reindex X.read lo width).map write

theorem separation_iff :
    X.separationTest Y lo width = true ↔ ∃ B, separates B X Y lo width :=
  (Algorithms.library.separation_iff ..).trans (sep_exists ..)

theorem index_iff :
    X.indexTest lo width = true ↔ ∃ B, equivalentIn B X lo width :=
  (Algorithms.library.index_iff ..).trans (eq_exists ..)

theorem separate_spec :
    match X.separate Y lo width with
    | none => ¬ ∃ B, separates B X Y lo width
    | some B => separates B X Y lo width := by
  have s := Algorithms.separate_spec X.read Y.read lo width
  unfold separate
  cases h : Algorithms.separate X.read Y.read lo width with
  | none =>
    rw [h] at s
    exact fun e => s ((sep_exists ..).mpr e)
  | some A =>
    rw [h] at s
    exact (sep_read X Y lo width (write A)).mp (by rwa [read_write])

theorem reindex_spec :
    match X.reindex lo width with
    | none => ¬ ∃ B, equivalentIn B X lo width
    | some B => equivalentIn B X lo width := by
  have s := Algorithms.reindex_spec X.read lo width
  unfold reindex
  cases h : Algorithms.reindex X.read lo width with
  | none =>
    rw [h] at s
    exact fun e => s ((eq_exists ..).mpr e)
  | some A =>
    rw [h] at s
    exact (eq_read X lo width (write A)).mp (by rwa [read_write])

/-- Exact sizes of the direct constructions on positive answers.
These functions do not query the decision procedure. -/
def separatorSize := Algorithms.separatorSize X.read Y.read lo width
def reindexSize := Algorithms.reindexSize X.read lo width

theorem separate_size (B : Table l) (ok : X.separate Y lo width = some B) :
    B.states = X.separatorSize Y lo width := by
  obtain ⟨A,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Algorithms.separate_size _ _ _ _ _ h

theorem reindex_size (B : Table l) (ok : X.reindex lo width = some B) :
    B.states = X.reindexSize lo width := by
  obtain ⟨A,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact Algorithms.reindex_size _ _ _ _ h

end Index.Table
