import Cost.DomainPieces

/-! Complete each unused sibling in a return by a whole accepting
run. The peak of a pipe counts the step sources and omits the hole. -/
namespace Index.Domain.Lower
open Factor
variable {l : Nat} {P : Aut l} {q x y : P.Q}

theorem retained_step (h : (tests P).schema.T q x y) :
    ∃ a, (trim P).delta a q x y := by
  obtain ⟨a,_,ok⟩ := List.any_eq_true.mp h
  exact ⟨a,ok⟩

namespace Pipe

def hole (P : Aut l) (q : P.Q) : Pipe P q q where
  path := []
  peak := 0
  fill := id
  stem := []
  display _ := rfl
  recover _ := rfl
  root _ h := h
  safe _ _ _ h := h
  same _ _ _ h := h
  high _ := rfl
  follow _ _ _ _ _ visit _ := by simpa

private def attach (a : Fin l) (q : P.Q) (b : Bool) (side t : Piece P) : Piece P
  | [] => (a,q)
  | d :: v => if d = b then t v else side v

def single (a : Fin l) (b : Bool)
    (step : P.delta a q (if b then y else x) (if b then x else y))
    (side : Piece P) (done : Done P y side)
    (T : Encoding.Fixed l) (eq : tree side = T.tree) : Pipe P q x where
  path := [b]
  peak := P.priority q
  fill := attach a q b side
  stem := [⟨a,b,T⟩]
  display t := by
    simp only [Encoding.fill,List.foldr_cons,List.foldr_nil,Encoding.Layer.fill,← eq]
    cases b <;> funext u <;> rcases u with _|⟨_|_,u⟩ <;> rfl
  recover t := by funext u; simp [below,attach]
  root _ _ := rfl
  safe := by
    intro t root n ok
    rintro (_|⟨d,v⟩) lt
    · have h : (side []).2 = y := done.1
      unfold Above at root
      cases b <;> simpa only [attach,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
        List.nil_append,h,root] using step
    · have short : v.length < n := by simp at lt; omega
      by_cases dir : d = b
      · simpa only [List.cons_append,attach,ite_eq_left dir] using ok v short
      · simpa only [List.cons_append,attach,ite_eq_right dir] using done.2.1 n v short
  same := by
    intro n t u h
    rintro (_|⟨d,v⟩) lt
    · rfl
    · simp [attach,h v (by simp at lt; omega)]
  high _ := by simp [sweep,pr,attach]
  follow := by
    intro s δ u t bad visit eq
    apply visit_child visit b
    intro other
    apply bad.avoid other (q := y)
    rw [below_append,eq]
    have sideEq : below (attach a q b side t) [!b] = side := by
      funext v
      simp [below,attach]
    rwa [sideEq]

def comp (C : Pipe P q x) (D : Pipe P x y) : Pipe P q y where
  path := C.path ++ D.path
  peak := max C.peak D.peak
  fill t := C.fill (D.fill t)
  stem := C.stem ++ D.stem
  display t := by rw [C.display,D.display]; simp [Encoding.fill,List.foldr_append]
  recover t := by rw [below_append,C.recover,D.recover]
  root t h := C.root _ (D.root t h)
  safe t h n ok := C.safe _ (D.root t h) n (D.safe t h n ok)
  same n t u h := C.same n _ _ (D.same n t u h)
  high t := by
    have e : below (pr P (C.fill (D.fill t))) C.path = pr P (D.fill t) :=
      congrArg (pr P) (C.recover _)
    rw [sweep_append,e,C.high,D.high]
  follow s δ a t bad visit eq := by
    rw [← List.append_assoc]
    exact D.follow _ _ _ _ bad (C.follow _ _ _ _ bad visit eq)
      (by rw [below_append,eq,C.recover])

theorem edge (e : (tests P).schema.Edge q x) : ∃ C : Pipe P q x, C.peak = P.priority q := by
  obtain ⟨_,_,z,h|h⟩ := e
  · obtain ⟨a,step⟩ := retained_step h
    obtain ⟨_,_,hz,leg⟩ := trim_step P step
    obtain ⟨side,T,done,eq⟩ := filler hz
    exact ⟨single a false leg side done T eq,rfl⟩
  · obtain ⟨a,step⟩ := retained_step h
    obtain ⟨_,hz,_,leg⟩ := trim_step P step
    obtain ⟨side,T,done,eq⟩ := filler hz
    exact ⟨single a true leg side done T eq,rfl⟩

end Pipe

theorem reach_pipe (h : (tests P).schema.Reach x q) : Nonempty (Pipe P x q) := by
  induction h with
  | refl => exact ⟨Pipe.hole _ _⟩
  | step edge _ ih =>
    obtain ⟨C,_⟩ := Pipe.edge edge
    obtain ⟨D⟩ := ih
    exact ⟨C.comp D⟩

private theorem segment (r : Nat → P.Q) (i j e : Nat) (le : i ≤ j)
    (steps : ∀ k, i ≤ k → k < j →
      (tests P).schema.Edge (r k) (r (k+1)) ∧ P.priority (r k) ≤ e) :
    ∃ C : Pipe P (r i) (r j), C.peak ≤ e ∧
      ∀ k, i ≤ k → k < j → P.priority (r k) ≤ C.peak := by
  induction gap : j-i generalizing i with
  | zero =>
    rw [show i = j by omega]
    exact ⟨Pipe.hole _ _,Nat.zero_le _,by omega⟩
  | succ m ih =>
    obtain ⟨edge,bound⟩ := steps i (Nat.le_refl _) (by omega)
    obtain ⟨C,peak⟩ := Pipe.edge edge
    obtain ⟨D,small,cover⟩ := ih (i+1) (by omega) (fun k a b => steps k (by omega) b) (by omega)
    refine ⟨C.comp D,?_,?_⟩
    · simp only [Pipe.comp,peak]
      omega
    · intro k lo hi
      simp only [Pipe.comp,peak]
      by_cases h : i = k
      · rw [← h]; exact Nat.le_max_left ..
      exact Nat.le_trans (cover k (by omega) hi) (Nat.le_max_right ..)

/-- The selected first edge is supplied by the common split. Its source
must be counted separately, including for a one-edge return. -/
theorem even_pipe (h : (tests P).schema.Even q x) :
    ∃ C : Pipe P x q, max (P.priority q) C.peak % 2 = 0 := by
  obtain ⟨r,i,j,e,lt,start,child,last,par,⟨k,lo,hi,hit⟩,steps⟩ := h
  obtain ⟨C,small,cover⟩ := segment (P := P) r (i+1) j e lt
    (fun m a b => steps _ (by omega) b)
  have first : P.priority (r i) ≤ e := (steps _ (Nat.le_refl _) lt).2
  have peak : P.priority (r k) = e := hit
  rw [← child,← last]
  refine ⟨C,?_⟩
  have eq : max (P.priority (r j)) C.peak = e := by
    rw [congrArg P.priority (last.trans start.symm)]
    by_cases h : i = k
    · rw [← h] at peak; omega
    have := cover k (by omega) hi
    omega
  rwa [eq]

end Index.Domain.Lower
