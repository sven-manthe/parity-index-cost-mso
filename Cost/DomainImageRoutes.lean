import Cost.DomainImageLocal
import Cost.DomainRead

/-! The two exit paths of a live frame are nonempty. Every bad branch
must use one of them. All interior priorities are zero and the entry
receives exactly the priority of the source state. -/
namespace Index.Domain.Encoding.Image
open Factor
open Factor.Odd (pref pref_add pref_succ)
open Cost.Prefix (maxEven_succ)
variable {l k n : Nat} {A : Aut k}

def dirs (s : Stem l) : Addr := s.map Layer.dir

def path (F : Frame l) (d : Bool) :=
  dirs F.stem ++ (d != F.swap) :: dirs (F.arm (d != F.swap))

theorem path_pos (F : Frame l) (d : Bool) : 0 < (path F d).length := by simp [path]; omega

theorem sub_wrap (s : Stem l) (p : Piece l n) :
    sub (wrap s p) (dirs s) = p := by
  induction s with
  | nil => rfl
  | cons L s ih =>
    rw [wrap]
    change sub _ (L.dir :: dirs s) = p
    cases L.dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> exact ih

theorem sub_path (F : Frame l) (p : Bool → Piece l n) (d : Bool) (c : Cmd l n) :
    sub (changeRoot c (join F p)) (path F d) = p d := by
  have eq : sub (changeRoot c (join F p)) (path F d) = sub (join F p) (path F d) := by
    have h := path_pos F d
    cases x : path F d with
    | nil => simp [x] at h
    | cons => rfl
  rw [eq,path,join,sub_append,sub_wrap]
  have swap : ((d != F.swap) != F.swap) = d := by cases d <;> cases F.swap <;> rfl
  cases h : (d != F.swap) <;> rw [h] at swap
  · exact (sub_wrap _ _).trans (congrArg p swap)
  · exact (sub_wrap _ _).trans (congrArg p swap)

private theorem quiet (s : Stem l) (p : Piece l A.states) (w : Addr) (i : Nat)
    (lt : i < (dirs s ++ w).length) (endp : ∀ j, j < w.length → pr A p (w.take j) = 0) :
    pr A (wrap s p) ((dirs s ++ w).take i) = 0 := by
  induction s generalizing i with
  | nil => exact endp i lt
  | cons L s ih =>
    change i < (L.dir :: (dirs s ++ w)).length at lt
    rw [wrap]
    change pr A _ ((L.dir :: (dirs s ++ w)).take i) = 0
    cases i with
    | zero => split <;> rfl
    | succ i =>
      cases L.dir <;> simp only [Bool.false_eq_true,ite_false,ite_true]
        <;> exact ih i (Nat.lt_of_succ_lt_succ lt)

private theorem quiet_arm (s : Stem l) (p : Piece l A.states) :
    ∀ j, j < (dirs s).length → pr A (wrap s p) ((dirs s).take j) = 0 := by
  intro j hj
  simpa using quiet (A := A) s p [] j (by simpa using hj) (by simp)

theorem quiet_path (F : Frame l) (p : Bool → Piece l A.states)
    (d : Bool) (i : Nat) (lt : i < (path F d).length) :
    pr A (join F p) ((path F d).take i) = 0 := by
  unfold path join
  apply quiet _ _ _ _ lt
  rintro (_|j) hj
  · rfl
  · cases e : (d != F.swap) <;> rw [e] at hj <;>
      exact quiet_arm (A := A) _ _ _ (Nat.lt_of_succ_lt_succ hj)

private theorem shift (δ : Word.Ray) (i : Nat) :
    pref δ (i+1) = δ 0 :: pref (fun j => δ (j+1)) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pref_succ,ih,pref_succ]; rfl

theorem fair_child {p : Piece l A.states} (h : Fair A p) (d : Bool) :
    Fair A (sub p [d]) := by
  intro δ
  let γ : Word.Ray := fun i => Nat.casesOn i d δ
  have tail := maxEven_succ.mpr (h γ)
  simp only [shift] at tail
  exact tail

theorem fair_pair {p q : Piece l A.states} (a : Fin l) :
    Fair A (pair a p q) ↔ Fair A p ∧ Fair A q := by
  constructor
  · exact fun h => ⟨fair_child h false,fair_child h true⟩
  · rintro ⟨h,g⟩ δ
    apply maxEven_succ.mp
    simp only [shift]
    cases δ 0
    · exact h _
    · exact g _

theorem fair_fixed (A : Aut k) (S : Fixed l) : Fair A (fixed S) :=
  fun _ => ⟨0,rfl,fun i => ⟨i,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩

theorem fair_wrap (s : Stem l) (p : Piece l A.states) :
    Fair A (wrap s p) ↔ Fair A p := by
  induction s with
  | nil => rfl
  | cons L s ih =>
    rw [wrap]
    split <;> simp only [fair_pair,fair_fixed,ih,true_and,and_true]

variable {δ : Word.Ray} {p q : Piece l A.states} {u : Addr}

def Bad (A : Aut k) (p : Piece l A.states) (δ : Word.Ray) :=
  ¬ MaxEven (fun i => pr A p (pref δ i))

/-- Ignore the entry itself, since it may have been overwritten by
a call state. The remaining descendants agree exactly. -/
def Tracks (p : Piece l n) (δ : Word.Ray) (u : Addr) (q : Piece l n) :=
  Visits δ u ∧ ∀ d v, p (u++d::v) = q (d::v)

theorem avoid (bad : Bad A p δ) {S : Fixed l} (t : Tracks p δ u (fixed S)) : False := by
  have zero (i) (hi : u.length+1 ≤ i) : pr A p (pref δ i) = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_assoc,pref_add,t.1,show 1+j=j+1 by omega,shift]
    rw [pr,t.2]; rfl
  exact bad ⟨0,rfl,fun i => ⟨u.length+1+i,by omega,zero _ (by omega)⟩,
    u.length+1,fun i hi => Nat.le_of_eq (zero i hi)⟩

theorem go {a : Fin l} {r : Piece l A.states}
    (t : Tracks p δ u (pair a q r)) :
    Tracks p δ (u++[δ u.length]) (if δ u.length then r else q) := by
  refine ⟨t.1.next,?_⟩
  intro d v
  rw [List.append_assoc,List.singleton_append,t.2]
  cases δ u.length <;> rfl

theorem follow (bad : Bad A p δ) {s : Stem l}
    (t : Tracks p δ u (wrap s q)) : Tracks p δ (u++dirs s) q := by
  induction s generalizing u with
  | nil => simpa [dirs,wrap] using t
  | cons L s ih =>
    rw [show u ++ dirs (L::s) = u ++ [L.dir] ++ dirs s by simp [dirs]]
    apply ih
    rw [wrap] at t
    cases h : L.dir <;> rw [h] at t <;> simp only [Bool.false_eq_true,ite_false,ite_true] at t
    all_goals
      have g := go t
      cases e : δ u.length <;> rw [e] at g
      all_goals first | exact g | exact (avoid bad g).elim

theorem through (bad : Bad A p δ) {F : Frame l} {r : Bool → Piece l A.states}
    (t : Tracks p δ u (join F r)) : ∃ d, Visits δ (u++path F d) := by
  have g := go (follow bad t)
  let d := δ (u++dirs F.stem).length
  refine ⟨d != F.swap,?_⟩
  have twice : ((d != F.swap) != F.swap) = d := by cases d <;> cases F.swap <;> rfl
  rw [path,twice,← List.append_assoc]
  cases e : δ (u++dirs F.stem).length <;> rw [e] at g
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true] at g
    simpa [d,e] using (follow bad g).1

end Index.Domain.Encoding.Image
