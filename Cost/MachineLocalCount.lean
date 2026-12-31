import Cost.MachineComparison
import Cost.MachinePacking

/-! A universal query for the restart counter. The last point before
a guessed ray suffix selects at most one restart. The query may
include a prefix of that row's cells. Each restart and its whole row
can be selected. -/
namespace Cost.Machine.Shape.Five
open Index Index.Factor Row Row.Binary

def Boundary (B : Branch) (u : Address) :=
  (B u).1 = true ∧ (B u).2.2 = false ∧ (B (u ++ [(B u).2.1])).2.2 = true

variable {B : Branch} {u v : Address}

theorem order {δ : Nat → Bool} (path : Represents B δ)
    (tail : Suffix B (fun u => (B u).2.2)) (selected : Boundary B u)
    (other : Boundary B v) : v.length ≤ u.length := by
  have dir := path.dir u.length
  rw [(path.onPath u).mp selected.1] at dir
  have marked (i) (le : u.length+1 ≤ i) : (B (Odd.pref δ i)).2.2 = true := by
    induction le with
    | refl => rw [Odd.pref_succ,dir,(path.onPath u).mp selected.1]; exact selected.2.2
    | @step i _ ih => rw [Odd.pref_succ,path.dir]; exact (tail.2 _ ih).2
  exact Nat.le_of_not_gt fun lt => by
    have impossible := marked _ lt
    rw [(path.onPath v).mp other.1,other.2.1] at impossible
    contradiction

theorem unique (path : Path B) (tail : Suffix B (fun u => (B u).2.2))
    (selected : Boundary B u) (other : Boundary B v) : u = v := by
  obtain ⟨δ,p⟩ := path_iff.mp path
  have eq := Nat.le_antisymm (order p tail other selected) (order p tail selected other)
  exact ((p.onPath u).mp selected.1).symm.trans
    ((congrArg (Odd.pref δ) eq).trans ((p.onPath v).mp other.1))

theorem select (u : Address) :
    ∃ B, Path B ∧ Suffix B (fun u => (B u).2.2) ∧ Boundary B u := by
  obtain ⟨δ,eq⟩ := Projection.Code.address_ray u
  let n := u.length+1
  let h := represents δ n
  have dir := h.dir u.length
  rw [eq] at dir
  refine ⟨branch δ n,path_iff.mpr ⟨δ,h⟩,cut_suffix h n,(h.onPath u).mpr eq,?_,?_⟩
  · simp [branch,cut,n]
  · change cut δ n (u ++ [(branch δ n u).2.1]) = true
    exact decide_eq_true ⟨(Answer.snoc ..).mpr ⟨eq,dir.symm⟩,by simp [n]⟩

variable {α C : Type} (t : Full α) (M : System α C)

def Regional (B : Branch) (w : Bits) :=
  Path B ∧ Suffix B (fun u => (B u).2.2) ∧ w [] = false ∧
  ∀ u d, w (u ++ [d]) = true → d = false ∧
    ((Boundary B u ∧ t u = .row true) ∨ (w u = true ∧ IsCell t u))

variable [Inhabited α]

def CountMarks (w : Bits) (Z : Monadic) :=
  ∀ u, w u = true → IsCell t u → M.second (t u).data.2.1 = true → Z u

def CountReply (B : Branch) (w : Bits) (Z : Monadic) :=
  Regional t B w → CountMarks t M w Z

variable {t} {w : Bits} {L : Nat}

omit [Inhabited α] in
theorem origin (ok : Regional t B w) (yes : w v = true) :
    ∃ u i, Boundary B u ∧ t u = .row true ∧ v = along u i ∧
      ∀ j < i, IsCell t (along u j) := by
  induction v using snoc_induction with
  | root => rw [ok.2.2.1] at yes; contradiction
  | child v d ih =>
    obtain ⟨rfl,start|⟨prev,cell⟩⟩ := ok.2.2.2 v d yes
    · exact ⟨v,0,start.1,start.2,rfl,by simp⟩
    obtain ⟨u,i,chosen,res,rfl,early⟩ := ih prev
    refine ⟨u,i+1,chosen,res,(along_succ ..).symm,?_⟩
    intro j lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l|rfl
    · exact early _ l
    · exact cell

theorem row_cells (gd : RawGuard t) (restart : t u = .row true) (fin : t (along u L) = .finish) :
    ∀ j < L, IsCell t (along u j) := by
  obtain ⟨T,a,_,rfl⟩ := (structural_iff t).mp ⟨gd.1,gd.2.1⟩
  obtain ⟨r,atU⟩ := row_of_encoded ⟨true,restart⟩
  intro j lt
  exact (inside_iff atU).mpr (by rwa [← (finish_iff atU _).mp fin])

def region (u : Address) (L : Nat) : Bits := by
  classical
  exact fun v => decide (∃ i < L, v = along u i)

theorem region_iff : region u L v = true ↔ ∃ i < L, v = along u i := by
  classical
  exact decide_eq_true_iff

theorem region_valid (gd : RawGuard t) (restart : t u = .row true) (fin : t (along u L) = .finish) :
    ∃ B, Regional t B (region u L) := by
  obtain ⟨B,path,tail,chosen⟩ := select u
  refine ⟨B,path,tail,?_,fun v d yes => ?_⟩
  · cases h : region u L [] with
    | false => rfl
    | true =>
      obtain ⟨i,_,eq⟩ := region_iff.mp h
      simp [along] at eq
  · obtain ⟨i,lt,eq⟩ := region_iff.mp yes
    cases i with
    | zero =>
      rw [along_zero] at eq
      obtain ⟨rfl,e⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
      exact ⟨by simpa using e,.inl ⟨chosen,restart⟩⟩
    | succ i =>
      rw [along_succ] at eq
      obtain ⟨rfl,e⟩ := List.append_inj eq (by simpa using congrArg List.length eq)
      exact ⟨by simpa using e,.inr ⟨region_iff.mpr ⟨i,by omega,rfl⟩,
        row_cells gd restart fin _ (by omega)⟩⟩

theorem local_counter (gd : RawGuard t) (b : Nat) :
    Counter M t b ↔ ∀ B w, ∃ Z, CountReply t M B w Z ∧ AtMost Z b := by
  constructor
  · intro small B w
    by_cases valid : Regional t B w ∧ ∃ v, w v = true
    · obtain ⟨ok,v,selected⟩ := valid
      obtain ⟨u,i,chosen,res,_⟩ := origin ok selected
      obtain ⟨L,fin⟩ := gd.2.1 u true res
      refine ⟨ones M t u L,?_,(ones_iff ..).mpr (small gd u res L fin)⟩
      intro _ z yes cell one
      obtain ⟨x,j,pick,_,eq,early⟩ := origin ok yes
      have := unique ok.1 ok.2.1 chosen pick
      subst x
      subst z
      refine ⟨j,?_,one,rfl⟩
      have inv : ¬ IsCell t (along u L) := by simp [IsCell,fin]
      rcases Nat.lt_trichotomy j L with lt|same|after
      · exact lt
      · exact False.elim (inv (same ▸ cell))
      · exact False.elim (inv (early L after))
    · exact ⟨fun _ => False,fun ok v yes => False.elim (valid ⟨ok,v,yes⟩),
        [],Nat.zero_le _,by simp⟩
  · intro test _ u res L fin
    obtain ⟨B,ok⟩ := region_valid gd res fin
    obtain ⟨Z,h,sites,le,sub⟩ := test B (region u L)
    apply (ones_iff ..).mp
    refine ⟨sites,le,?_⟩
    rintro _ ⟨j,lt,one,rfl⟩
    exact sub _ (h ok _ (region_iff.mpr ⟨j,lt,rfl⟩) (row_cells gd res fin j lt) one)

end Cost.Machine.Shape.Five
