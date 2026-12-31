import Cost.DomainCountPath

/-! A finite path automaton launching independent parity runs on
all side trees. No hypothesis on uniqueness of the chosen path. -/
namespace Index.Domain.Count
open Factor Round
open Factor.Odd (pref pref_succ)
variable {l : Nat} {X : Type}

structure Spine (l : Nat) (X : Type) where
  states : Listing X
  init : X → Bool
  priority : X → Nat
  side : Aut l
  act : X → Fin l → Bool → X → side.Q → Bool

namespace Spine
variable (M : Spine l X)

def table : Listing (X ⊕ M.side.Q) :=
  ⟨M.states.elems.map Sum.inl ++ (List.finRange M.side.states).map Sum.inr,by
    rintro (a|b)
    · simp [M.states.covers a]
    · simp⟩

def rule (a : Fin l) : X ⊕ M.side.Q → X ⊕ M.side.Q → X ⊕ M.side.Q → Bool
  | .inl q,.inl x,.inr y => M.act q a false x y
  | .inl q,.inr y,.inl x => M.act q a true x y
  | .inr q,.inr x,.inr y => M.side.delta a q x y
  | _,_,_ => false

def aut : Aut l where
  states := M.table.elems.length
  initial q := (M.table.read q).elim M.init (fun _ => false)
  priority q := (M.table.read q).elim M.priority M.side.priority
  delta a q x y := M.rule a (M.table.read q) (M.table.read x) (M.table.read y)

def Move (q : X) (x : Layer l) (r : X) :=
  ∃ z, M.act q x.label x.dir r z ∧ (fromState M.side z).accepts x.side

def Traces (f : Nat → Layer l) :=
  ∃ p : Nat → X, M.init (p 0) ∧ (∀ i, M.Move (p i) (f i) (p (i+1))) ∧
    MaxEven (fun i => M.priority (p i))

private theorem side_iff {q : M.aut.Q} {z : M.side.Q} (first : M.table.read q = .inr z)
    (t : InputTree l) :
    (fromState M.aut q).accepts t ↔ (fromState M.side z).accepts t := by
  classical
  constructor
  · rintro ⟨ρ,h⟩
    let r (u : Addr) := M.table.read (ρ u)
    have start : r [] = .inr z := (congrArg M.table.read (root_state M.aut h)).trans first
    have step : ∀ u, M.rule (t u) (r u) (r (u++[false])) (r (u++[true])) := h.1.2
    have fair : ∀ d : Word.Ray, MaxEven (fun i =>
      (r (pref d i)).elim M.priority M.side.priority) := h.2
    have ex (u : Addr) : ∃ s, r u = .inr s := by
      induction u using Labeling.snocInd with
      | nil => exact ⟨_,start⟩
      | snoc u d ih =>
        obtain ⟨s,e⟩ := ih
        have k := step u
        cases x : r (u++[false]) <;> cases y : r (u++[true]) <;> cases d <;>
          simp [rule,e,x,y] at k ⊢
    obtain ⟨p,eq⟩ := Classical.axiomOfChoice ex
    have init : p [] = z := Sum.inr.inj ((eq []).symm.trans start)
    simp only [eq,rule,Sum.elim] at step fair
    exact ⟨p,⟨decide_eq_true init,step⟩,fair⟩
  · rintro ⟨ρ,h⟩
    let r (u : Addr) := if u = [] then q else M.table.code (.inr (ρ u))
    have eq (u : Addr) : M.table.read (r u) = .inr (ρ u) := by
      by_cases e : u = []
      · subst u; simpa [r,root_state M.side h] using first
      · simp [r,e]
    refine ⟨r,⟨decide_eq_true (by simp [r]),?_⟩,?_⟩
    · change ∀ u, M.rule (t u) (M.table.read (r u)) (M.table.read (r (u++[false])))
        (M.table.read (r (u++[true])))
      simp only [eq,rule]
      exact h.1.2
    · change ∀ d : Word.Ray, MaxEven (fun i =>
        (M.table.read (r (pref d i))).elim M.priority M.side.priority)
      simp only [eq,Sum.elim]
      exact h.2

private theorem along [DecidableEq X] (f : Nat → Layer l) (p : Nat → X)
    (step : ∀ i, M.Move (p i) (f i) (p (i+1)))
    (par : MaxEven (fun i => M.priority (p i))) :
    (fromState M.aut (M.table.code (.inl (p 0)))).accepts (roll f) := by
  let q (i) := M.table.code (.inl (p i))
  refine roll_run M.aut f q ?_ ?_
  · intro i
    obtain ⟨z,k,a⟩ := step i
    refine ⟨M.table.code (.inr z),?_,(M.side_iff (Listing.read_code ..) _).mpr a⟩
    cases e : (f i).dir <;> simp [aut,q,rule] <;> rwa [e] at k
  · simpa only [aut,q,Listing.read_code,Sum.elim] using par

theorem accepts_iff (t : InputTree l) :
    M.aut.accepts t ↔ ∃ f, roll f = t ∧ M.Traces f := by
  classical
  constructor
  · rintro ⟨ρ,h⟩
    let r (u : Addr) := M.table.read (ρ u)
    have init : (r []).elim M.init (fun _ => false) = true := h.1.1
    have step : ∀ u, M.rule (t u) (r u) (r (u++[false])) (r (u++[true])) := h.1.2
    have fair : ∀ d : Word.Ray, MaxEven (fun i =>
      (r (pref d i)).elim M.priority M.side.priority) := h.2
    have start : ∃ x, r [] = .inl x := by
      cases eq : r [] <;> simp [eq] at init ⊢
    obtain ⟨d,k⟩ := bad_branch (M := fun u => ∃ x, r u = .inl x) start (by
      rintro u ⟨x,eq⟩
      have leg := step u
      cases a : r (u++[false]) <;> cases b : r (u++[true]) <;> simp [rule,eq,a,b] at leg
      · exact ⟨false,_,a⟩
      · exact ⟨true,_,b⟩)
    obtain ⟨p,eq⟩ := Classical.axiomOfChoice k
    refine ⟨frames t d,roll_frames _ _,p,?_,?_,?_⟩
    · have eq0 : r [] = .inl (p 0) := eq 0
      rw [eq0] at init; exact init
    · intro i
      have leg := step (pref d i)
      have next := eq (i+1)
      rw [pref_succ] at next
      rw [eq] at leg
      have side (z) (e : r (pref d i ++ [!d i]) = .inr z) :
          (fromState M.side z).accepts (frames t d i).side :=
        (M.side_iff e _).mp ⟨_,subtree M.aut h _⟩
      cases dir : d i <;> rw [dir] at next
      · cases b : r (pref d i ++ [true]) <;> rw [next,b] at leg
        · cases leg
        exact ⟨_,by simp only [frames,dir]; exact leg,side _ (by simpa [dir] using b)⟩
      · cases a : r (pref d i ++ [false]) <;> rw [a,next] at leg
        · cases leg
        exact ⟨_,by simp only [frames,dir]; exact leg,side _ (by simpa [dir] using a)⟩
    · simpa only [eq,Sum.elim] using fair d
  · rintro ⟨f,rfl,p,init,step,par⟩
    exact (root_iff ..).mpr ⟨_,by simp [aut,init],M.along f p step par⟩

theorem from_iff [DecidableEq X] (q : X) (t : InputTree l) (initial : ∀ x, M.init x ↔ x = q) :
    (fromState M.aut (M.table.code (.inl q))).accepts t ↔ M.aut.accepts t := by
  constructor
  · intro h
    refine (root_iff ..).mpr ⟨_,?_,h⟩
    simp [aut,initial]
  · intro h
    obtain ⟨f,rfl,p,init,step,par⟩ := (M.accepts_iff _).mp h
    rw [← (initial _).mp init]
    exact M.along f p step par

end Spine
end Index.Domain.Count
