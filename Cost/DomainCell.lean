import Cost.DomainSplit

/-! Two copies of a return pair form a cell. It continues at 00 and 1
and displays the symbol at 01. The duplicated first return does not
change its maximum. -/
namespace Index.Domain.Lower
open Factor Challenge
variable {l : Nat} {P : Aut l} {q : P.Q}

theorem Same.weaken {X : Type} {s t : Addr → X} {n} (h : Same (n+1) s t) :
    Same n s t := fun u hu => h _ (by omega)

theorem Same.ident {X : Type} (s : Addr → X) (n) : Same n s s := fun _ _ => rfl

namespace Split
variable (C : Split P q)

def route (v : Addr) : Route :=
  ⟨v,C.swap,fun d => (C.arm d).path ++ if d then [] else C.path false⟩
def marker := C.path false ++ C.path true

theorem path0 (v) : (C.route v).path false = C.path false ++ C.path false := rfl
theorem path1 (v) : (C.route v).path true = C.path true := by simp [Route.path,route,path]

def cell (tag : Piece P) (s : Bool → Piece P) :=
  C.pair (C.pair (s false) tag) (s true)

theorem symbol (tag : Piece P) (s : Bool → Piece P) :
    below (C.cell tag s) C.marker = tag := by
  rw [marker,below_append,cell,pair,C.recover]
  change below (C.pair _ _) _ = _
  rw [pair,C.recover]; rfl

theorem read (tag : Piece P) (s : Bool → Piece P) (v d) :
    below (C.cell tag s) ((C.route v).path d) = s d := by
  cases d
  · rw [path0,below_append,cell,pair,C.recover]
    change below (C.pair _ _) _ = _
    rw [pair,C.recover]; rfl
  · rw [path1,cell,pair,C.recover]; rfl

theorem cell_safe {tag : Piece P} (ok : Done P q tag) {s : Bool → Piece P} (n)
    (r : ∀ d, Above P q (s d)) (h : ∀ d, Safe P (s d) n) :
    Safe P (C.cell tag s) (n+1) := by
  apply C.safe
  · intro d; cases d
    · rfl
    · exact r _
  · intro d; cases d
    · intro u hu
      exact C.safe (fun b => if b then tag else s false) n
        (by intro b; cases b; exact r _; exact ok.1)
        (by intro b; cases b; exact h _; exact ok.2.1 _) u (by omega)
    · exact h _

theorem cell_same (tag : Piece P) (n) (s t : Bool → Piece P)
    (h : ∀ d, Same n (s d) (t d)) : Same (n+1) (C.cell tag s) (C.cell tag t) := by
  unfold cell pair
  apply C.same
  intro d; cases d
  · apply Same.weaken
    simp only [Bool.false_eq_true,ite_false]
    apply C.same
    intro b; cases b
    · exact h _
    · exact Same.ident _ _
  · exact h _

theorem cell_high (tag : Piece P) (s : Bool → Piece P) (d) :
    sweep (pr P (C.cell tag s)) ((C.route []).path d) = C.peak d := by
  cases d
  · rw [path0,sweep_append,cell,pair,C.high]
    rw [show ∀ (T : Piece P) v, below (pr P T) v = pr P (below T v) from fun _ _ => rfl]
    rw [C.recover]
    change max _ (sweep (pr P (C.pair (s false) tag)) (C.path false)) = _
    rw [pair,C.high,Nat.max_self]
  · rw [path1,cell,pair,C.high]

theorem cell_follow {t : Piece P} {δ : Word.Ray} {a : Addr} {tag : Piece P}
    {s : Bool → Piece P} (bad : Bad P t δ) (v : Visits δ a) (ok : Done P q tag)
    (e : below t a = C.cell tag s) :
    Visits δ (a ++ (C.route []).path (δ a.length != C.swap)) := by
  unfold cell pair at e
  have w := C.follow bad v e
  cases h : δ a.length != C.swap <;> rw [h] at w
  · have eq : below t (a++C.path false) = C.pair (s false) tag := by
      rw [below_append,e,C.recover]; rfl
    have z := C.follow bad w eq
    cases b : δ (a++C.path false).length != C.swap <;> rw [b] at z
    · rwa [C.path0,← List.append_assoc]
    · exfalso; apply bad.avoid (q := q) z
      rw [below_append,eq,pair,C.recover]
      exact ok
  · rwa [C.path1]

end Split
end Index.Domain.Lower
