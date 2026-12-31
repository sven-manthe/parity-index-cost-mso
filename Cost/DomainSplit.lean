import Cost.DomainPieces

/-! A pair of returns from a common transition. Physical directions
can be interchanged so that the first return is even. -/
namespace Index.Domain.Lower
open Factor Challenge
variable {l : Nat} {P : Aut l} {q : P.Q}

structure Split (P : Aut l) (q : P.Q) where
  swap : Bool
  x : Bool → P.Q
  label : Fin l
  step : P.delta label q (x (false != swap)) (x (true != swap))
  arm : ∀ d, Pipe P (x d) q

namespace Split
variable (C : Split P q)

def path (d : Bool) : Addr := (d != C.swap) :: (C.arm d).path
def peak (d : Bool) := max (P.priority q) (C.arm d).peak

def join (s : Bool → Piece P) : Piece P
  | [] => (C.label,q)
  | b::u => let d := b != C.swap; (C.arm d).fill (s d) u

theorem flip2 (b : Bool) : ((b != C.swap) != C.swap) = b := by
  cases C.swap <;> cases b <;> rfl

theorem next (s : Bool → Piece P) (d : Bool) :
    below (C.join s) [d != C.swap] = (C.arm d).fill (s d) := by
  funext u; simp only [below,List.cons_append,List.nil_append,join]; rw [C.flip2]

theorem recover (s : Bool → Piece P) (d : Bool) :
    below (C.join s) (C.path d) = s d := by
  change below _ ([_] ++ _) = _
  rw [below_append,C.next,(C.arm d).recover]

theorem root (s : Bool → Piece P) : Above P q (C.join s) := rfl

theorem safe (s : Bool → Piece P) (n) (r : ∀ d, Above P q (s d))
    (h : ∀ d, Safe P (s d) n) : Safe P (C.join s) (n+1) := by
  have top (b) := (C.arm (b != C.swap)).root _ (r (b != C.swap))
  rintro (_|⟨b,u⟩) hu
  · have step := C.step
    unfold Above at top
    rw [← top false,← top true] at step
    exact step
  · exact (C.arm (b != C.swap)).safe _ (r _) _ (h _) u (by simpa using hu)

theorem same (n) (s t : Bool → Piece P) (h : ∀ d, Same n (s d) (t d)) :
    Same (n+1) (C.join s) (C.join t) := by
  rintro (_|⟨b,u⟩) hu
  · rfl
  · exact (C.arm (b != C.swap)).same n _ _ (h _) u (by simpa using hu)

theorem high (s : Bool → Piece P) (d : Bool) :
    sweep (pr P (C.join s)) (C.path d) = C.peak d := by
  rw [path,sweep]
  change max (P.priority q) (sweep (pr P (below (C.join s) [d != C.swap])) _) = _
  rw [C.next,(C.arm d).high]; rfl

theorem follow {t : Piece P} {δ : Word.Ray} {a : Addr} {s : Bool → Piece P}
    (bad : Bad P t δ) (v : Visits δ a) (e : below t a = C.join s) :
    Visits δ (a ++ C.path (δ a.length != C.swap)) := by
  let d := δ a.length != C.swap
  have h : Visits δ (a++[d != C.swap]) := by unfold d; rw [C.flip2]; exact v.next
  have w := (C.arm d).follow t δ _ (s d) bad h (by rw [below_append,e,C.next])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,path,d] using w

theorem done (s : Bool → Piece P) (h : ∀ d, Done P q (s d)) : Done P q (C.join s) := by
  refine ⟨C.root _,fun n u hu => C.safe _ n (fun d => (h d).1)
    (fun d => (h d).2.1 _) u (by omega),fun δ => ?_⟩
  apply Classical.byContradiction
  intro bad
  have b : Bad P (C.join s) δ := bad
  have v := C.follow (a := []) (s := s) b rfl rfl
  apply b.avoid (q := q) v
  rw [List.nil_append,C.recover]
  exact h _

def pair (s t : Piece P) := C.join (fun d => if d then t else s)
theorem pair_done {s t : Piece P} (hs : Done P q s) (ht : Done P q t) :
    Done P q (C.pair s t) := C.done _ (by intro d; cases d; exact hs; exact ht)

end Split
end Index.Domain.Lower
