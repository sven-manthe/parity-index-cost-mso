import Cost.DomainEncoding
import Cost.DomainPipes
import Cost.DomainAssemble

/-! The inverse construction enumerates state and peak pairs at the
end of a finite stem. The empty stem contributes zero to the maximum.
Fixed side tests use nonemptiness against the generated singleton. -/
namespace Index.Domain.Encoding.Preimage
open Factor Lower
open Cost.Prefix (inhabitedTree inhabitedTree_iff)
variable {l : Nat} (A : Aut l)

def fixedTest (q : A.Q) (F : Encoding.Fixed l) :=
  inhabitedTree (meet (fromState A q) F.gen.aut)

def labels (p : Piece A) : InputTree l := Prod.fst ∘ p

theorem fixed_iff (q : A.Q) (F : Encoding.Fixed l) :
    fixedTest A q F ↔ (fromState A q).accepts F.tree := by
  simp [fixedTest,inhabitedTree_iff,meet_iff,F.gen.singleton,Encoding.Fixed.tree]

theorem fixed_done {q : A.Q} {F : Encoding.Fixed l} (h : fixedTest A q F) :
    ∃ p, Done A q p ∧ labels A p = F.tree := by
  obtain ⟨r,ok⟩ := (fixed_iff A q F).mp h
  exact ⟨fun u => (F.tree u,r u),done_iff.mpr ok,rfl⟩

theorem subdone {p : Piece A} {q : A.Q} (h : Done A q p) (u : Addr) :
    Done A (p u).2 (below p u) :=
  done_iff.mpr (subtree _ (done_iff.mp h) u)

def way (S : Stem l) : Addr := S.map Layer.dir

def allowed (L : Layer l) (q x : A.Q) :=
  (List.finRange A.states).any fun y =>
    A.delta L.label q (if L.dir then y else x) (if L.dir then x else y) && fixedTest A y L.side

def table : Stem l → A.Q → List (A.Q × Nat)
  | [],q => [(q,0)]
  | L::S,q => (List.finRange A.states).flatMap fun x =>
    if allowed A L q x then
      (table S x).map fun t => (t.1,max (A.priority q) t.2)
    else []

theorem table_cons (L : Layer l) (S : Stem l) (q z : A.Q) (m : Nat) :
    (z,m) ∈ table A (L::S) q ↔ ∃ x, allowed A L q x ∧
      ∃ n, (z,n) ∈ table A S x ∧ max (A.priority q) n = m := by
  simp only [table,List.mem_flatMap,List.mem_finRange,true_and]
  apply exists_congr
  intro x
  cases allowed A L q x <;> simp
  exact ⟨fun ⟨_,b,mem,rfl,eq⟩ => ⟨b,mem,eq⟩,fun ⟨b,mem,eq⟩ => ⟨z,b,mem,rfl,eq⟩⟩

theorem table_read (S : Stem l) (p : Piece A) (q : A.Q) (t : InputTree l)
    (ok : Done A q p) (eq : labels A p = fill S t) :
    labels A (below p (way S)) = t ∧
      ((p (way S)).2,sweep (pr A p) (way S)) ∈ table A S q := by
  induction S generalizing p q with
  | nil =>
    have root : (p []).2 = q := ok.1
    exact ⟨eq,by simp [way,table,sweep,root]⟩
  | cons L S ih =>
    have main : labels A (below p [L.dir]) = fill S t := by
      change below (labels A p) _ = _
      rw [eq,fill,List.foldr_cons,Layer.fill]
      cases L.dir <;> rfl
    have side : labels A (below p [!L.dir]) = L.side.tree := by
      change below (labels A p) _ = _
      rw [eq,fill,List.foldr_cons,Layer.fill]
      cases L.dir <;> rfl
    have step : allowed A L q (p [L.dir]).2 := by
      apply List.any_eq_true.mpr
      refine ⟨(p [!L.dir]).2,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · have a : (p []).1 = L.label := by
          change labels A p [] = _
          rw [eq,fill,List.foldr_cons,Layer.fill]
          cases L.dir <;> rfl
        have r : (p []).2 = q := ok.1
        rw [← a,← r]
        cases L.dir <;> exact ok.2.1 1 [] (by decide)
      · rw [fixed_iff,← side]
        exact ⟨_,done_iff.mp (subdone A ok _)⟩
    obtain ⟨out,mem⟩ := ih _ _ (subdone A ok [L.dir]) main
    refine ⟨out,(table_cons ..).mpr ⟨_,step,_,mem,?_⟩⟩
    have root : (p []).2 = q := ok.1
    rw [← root]
    rfl

theorem table_pipe {S : Stem l} {q x : A.Q} {m : Nat} (h : (x,m) ∈ table A S q) :
    ∃ C : Pipe A q x, C.path = way S ∧ C.peak = m ∧
      ∀ p, labels A (C.fill p) = fill S (labels A p) := by
  induction S generalizing q m with
  | nil =>
    simp [table] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Pipe.hole _ _,rfl,rfl,fun _ => rfl⟩
  | cons L S ih =>
    obtain ⟨z,hz,n,mem,rfl⟩ := (table_cons ..).mp h
    obtain ⟨y,_,a⟩ := List.any_eq_true.mp hz
    obtain ⟨legal,test⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨s,done,eq⟩ := fixed_done A test
    obtain ⟨D,path,peak,read⟩ := ih mem
    let C : Pipe A q z := Pipe.single _ L.dir legal s done L.side eq
    have outer (p : Piece A) : labels A (C.fill p) = L.fill (labels A p) := by
      unfold C Layer.fill
      rw [← eq]
      generalize e : L.dir = b at legal ⊢
      cases b <;> funext u <;> rcases u with _|⟨_|_,u⟩ <;> rfl
    refine ⟨C.comp D,?_,?_,fun p => ?_⟩
    · simp only [Pipe.comp,path]; rfl
    · simp only [Pipe.comp,peak]; rfl
    · change labels A (C.fill (D.fill p)) = _
      rw [outer,read]; rfl

end Index.Domain.Encoding.Preimage
