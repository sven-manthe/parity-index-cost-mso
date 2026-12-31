import Cost.Binary
import Cost.Lift
import Cost.Contract
import Cost.Logic

namespace Cost.Row.Binary
open Classical
variable {α : Type} {T : Tree α} {X : Deco} {r : Addr} {h p : Nat}
  {e : Mark} {u : Address} {a f : Bool}

theorem row_match (live : Live T r) (atU : node T u = .row r) (a : Bool) :
    MatchAt (joint T X) T X (Rep T X) read (.row r a) (pos u (.row a)) := by
  have cell : node T (u ++ [false]) = .cell r 0 := by simp [child_eq,atU,child]
  cases sel : X r with
  | length =>
    have lab : label T X u = .length := by simp [label,atU,letter,sel]
    exact .inl ⟨_,.length sel,.skip
      (force lab (fun _ => .length) (by intros; cases ‹Rule ..›; simp))
      (finish_row cell sel (Nat.zero_le _))⟩
  | test p e =>
    have lab : label T X u = .test := by simp [label,atU,letter,sel]
    have atD : Rep T X (.digit r 0 a false) (pos (u ++ [false]) (.digit a false)) :=
      .digit live cell sel (Nat.zero_le _) (by simp)
    refine .inr ⟨?_,?_,?_⟩
    · intro k bill
      cases bill with
      | length l => simp [l] at sel
    · intro m o z step
      cases step
      exact ⟨_,fires lab .test,.here atD⟩
    · intro m o q edge
      obtain ⟨b,v,rule,rfl⟩ := unfold_edge lab edge
      cases rule
      exact ⟨_,.enter sel,.here atD⟩

theorem a_match (live : Live T r) (atU : node T u = .cell r h)
    (test : X r = .test p e) (lt : h < p) (inside : h < T.len r)
    (late : f = true → 0 < h) (a : Bool) :
    MatchAt (joint T X) T X (Rep T X) read (.digit r h a f) (pos u (.digit a f)) := by
  have lab : label T X u = .digit false false := by simp [label,atU,letter,test,inside,lt]
  have next (name frozen : Bool) :
      Rep T X (.digit r (h+1) name frozen) (pos (u ++ [false]) (.digit name frozen)) :=
    .digit live (cell_main atU inside) test lt (by simp)
  have slot := cell_slot atU inside
  refine .inr ⟨fun _ bill => (by cases bill),?_,?_⟩
  · intro m o z step
    cases step with
    | more _ _ go => exact ⟨_,fires lab (.more go),.here (next _ _)⟩
    | main sel _ => simp [test] at sel; omega
    | @side _ _ _ _ _ _ _ y v _ _ _ go =>
      exact ⟨_,fires lab (.side go),side_path live (side_valid inside late go) slot v⟩
  · intro m o q edge
    obtain ⟨b,v,rule,rfl⟩ := unfold_edge lab edge
    cases rule with
    | more go => exact ⟨_,.more test lt go,.here (next _ _)⟩
    | side go =>
      exact ⟨_,.side test (Nat.le_of_lt lt) go,side_path live (side_valid inside late go) slot _⟩


theorem b_match (live : Live T r) (atU : node T u = .cell r p)
    (test : X r = .test p e) (after : p < e.slot) (valid : Valid T r e)
    (ns : ¬ T.stop r e) (late : f = true → 0 < p) (a : Bool) :
    MatchAt (joint T X) T X (Rep T X) read (.digit r p a f) (pos u (.digit a f)) := by
  have inside := Nat.lt_trans after valid.1
  have lab : label T X u = .digit true (decide (Exc T X r p e)) := by
    simp [label,atU,letter,test,inside]
  have main := route live test valid ns (cell_main atU inside) (Nat.lt_succ_self p) after
  have slot := cell_slot atU inside
  refine .inr ⟨fun _ bill => (by cases bill),?_,?_⟩
  · intro m o z step
    cases step with
    | more sel lt _ => simp [test] at sel; omega
    | main sel go =>
      rw [test] at sel
      cases sel
      exact ⟨_,fires lab (.last (by simpa using go)),main _⟩
    | @side _ _ _ _ _ _ _ y v _ _ _ go =>
      exact ⟨_,fires lab (.side go),side_path live (side_valid inside late go) slot v⟩
  · intro m o q edge
    obtain ⟨b,v,rule,rfl⟩ := unfold_edge lab edge
    cases rule with
    | last go => exact ⟨_,.main test (by simpa using go),main _⟩
    | side go =>
      exact ⟨_,.side test (Nat.le_refl _) go,side_path live (side_valid inside late go) slot _⟩


noncomputable def expansion (guard : Guard T) (legal : Legal T X) :
    Expansion (joint T X) T X start where
  R := Rep T X
  enabled _ _ := rfl
  read := read
  move := move
  decode := decode _
  first m a := ⟨_,fires (l := label T X) (u := []) (c := .start) rfl .split,
    .row .root rfl⟩
  only := by
    intro m o q edge
    obtain ⟨b,v,rule,rfl⟩ := unfold_edge (l := label T X) (u := []) (c := .start) rfl edge
    cases rule
    exact ⟨rfl,_,.row .root rfl⟩
  matchAt := by
    intro l q rep
    cases rep with
    | row live atU => exact row_match live atU _
    | stop atU =>
      exact .inl ⟨0,.stop,done (l := label T X) (by simp [label,atU,letter]) _⟩
    | @digit r u h p e a f live atU test le late =>
      obtain ⟨after,valid,d,eff,big⟩ := legal r live p e test
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · subst h
        exact b_match live atU test after valid (selected_live guard live valid eff big) late a
      · exact a_match live atU test lt (Nat.lt_trans (Nat.lt_trans lt after) valid.1) late a

/-- At every cap, including zero, the finite binary game and the
row plan are equivalent for each individual legal decoration. -/
theorem exact_cap (guard : Guard T) (legal : Legal T X) (b : Nat) :
    Game.Wins (joint T X) b start ↔ Nonempty (Plan T X b) :=
  ⟨Contract.contract (expansion guard legal),
    fun ⟨P⟩ => Lift.lift (expansion guard legal) P⟩

end Cost.Row.Binary
