import Cost.Alphabet
import Cost.Public

/-! Address decoder for initial, round, position/end, slot, mark,
stop and padding nodes. No private state enters the decoder. -/
namespace Cost.Row.Binary
open Classical

inductive Node where
  | start | pad | stop
  | row (r : Addr)
  | cell (r : Addr) (h : Nat)
  | slot (r : Addr) (h : Nat)
  | mark (r : Addr) (e : Mark)
deriving DecidableEq

variable {α : Type} (T : Tree α) (X : Deco)

noncomputable def child : Node → Bool → Node
  | .start, false => .row []
  | .row r, false => .cell r 0
  | .cell r h, b => if h < T.len r then
      (if b then .slot r h else .cell r (h+1)) else .pad
  | .slot r h, b => if b && h == 0 then .pad else .mark r ⟨!b,h⟩
  | .mark r e, false => if T.stop r e then .stop else .row (r ++ [e])
  | _, _ => .pad

noncomputable def node (u : Address) := u.foldl (child T) .start

theorem child_eq (u : Address) (b : Bool) :
    node T (u ++ [b]) = child T (node T u) b := by simp [node]

noncomputable def letter : Node → Letter
  | .start => .start
  | .row r => match X r with
    | .length => .length
    | .test .. => .test
  | .cell r h =>
    if h < T.len r then
      match X r with
      | .length => .pay
      | .test p e =>
        if h < p then .digit false false
        else if h = p then .digit true (decide (Exc T X r p e))
        else if h = e.slot then .turn else .pass
    else .done
  | .slot r _ => match X r with
    | .length => .slot false
    | .test _ e => .slot e.yes
  | .mark .. => .mark
  | _ => .done

noncomputable def label (u : Address) : Letter := letter T X (node T u)
noncomputable def joint := code (label T X)
def start := pos [] .start

inductive Rep : Loc → game.Pos → Prop
  | row {r u a} (live : Live T r) (atU : node T u = .row r) :
      Rep (.row r a) (pos u (.row a))
  | digit {r u h p e a f} (live : Live T r) (atU : node T u = .cell r h)
      (test : X r = .test p e) (le : h ≤ p) (late : f = true → 0 < h) :
      Rep (.digit r h a f) (pos u (.digit a f))
  | stop {u a} (atU : node T u = .stop) : Rep .halt (pos u (.row a))

variable {T X} {r : Addr} {h p : Nat} {e : Mark} {u : Address}

theorem cell_main (atU : node T u = .cell r h) (lt : h < T.len r) :
    node T (u ++ [false]) = .cell r (h+1) := by simp [child_eq,atU,child,lt]

theorem cell_slot (atU : node T u = .cell r h) (lt : h < T.len r) :
    node T (u ++ [true]) = .slot r h := by simp [child_eq,atU,child,lt]

theorem via_slot (atU : node T u = .slot r e.slot) (valid : Valid T r e) :
    node T (u ++ [!e.yes]) = .mark r e := by
  obtain ⟨y,h⟩ := e
  cases y with
  | true => simp [child_eq,atU,child]
  | false =>
    have pos : 0 < h := valid.2 rfl
    simp [child_eq,atU,child,Nat.ne_of_gt pos]

theorem finish_row (atU : node T u = .cell r h) (sel : X r = .length) (le : h ≤ T.len r) :
    Finish (joint T X) (pos u .count) (T.len r - h) := by
  generalize eq : T.len r - h = n
  induction n generalizing h u with
  | zero =>
    exact done (l := label T X) (by simp [label,atU,letter,show ¬ h < T.len r by omega]) _
  | succ n ih =>
    have lt : h < T.len r := by omega
    have pay : label T X u = .pay := by simp [label,atU,letter,lt,sel]
    exact .pay (force pay (fun _ => .pay) (by intros; cases ‹Rule ..›; simp))
      (ih (cell_main atU lt) lt (by omega))

theorem mark_path (live : Live T r) (valid : Valid T r e)
    (atU : node T u = .mark r e) (a : Bool) :
    Skips (joint T X) (Rep T X (dest T r e a)) (pos u (.mark a)) := by
  have lab : label T X u = .mark := by simp [label,atU,letter]
  apply Skips.step (force lab (fun _ => .mark) (by intros; cases ‹Rule ..›; simp))
  apply Skips.here
  by_cases stop : T.stop r e
  · simp only [dest,stop,↓reduceIte]
    exact .stop (by simp [child_eq,atU,child,stop])
  · simp only [dest,stop,↓reduceIte]
    exact .row (.next live valid stop) (by simp [child_eq,atU,child,stop])

theorem side_path (live : Live T r) (valid : Valid T r e)
    (atU : node T u = .slot r e.slot) (a : Bool) :
    Skips (joint T X) (Rep T X (dest T r e a)) (pos u (.side a e.yes)) := by
  have lab : ∃ y, label T X u = .slot y := by
    simp only [label,atU,letter]
    cases X r <;> exact ⟨_,rfl⟩
  obtain ⟨y,lab⟩ := lab
  exact .step (force lab (fun _ => .via) (by intros; cases ‹Rule ..›; simp))
    (mark_path live valid (via_slot atU valid) a)


theorem route (live : Live T r) (test : X r = .test p e)
    (valid : Valid T r e) (ns : ¬T.stop r e) (atU : node T u = .cell r h)
    (after : p < h) (le : h ≤ e.slot) (a : Bool) :
    Skips (joint T X) (Rep T X (.row (r ++ [e]) a)) (pos u (.route a)) := by
  generalize eq : e.slot-h = n
  induction n generalizing u h with
  | zero =>
    have he : h = e.slot := by omega
    subst h
    have lab : label T X u = .turn := by
      simp [label,atU,letter,valid.1,test,Nat.not_lt_of_ge (Nat.le_of_lt after),Nat.ne_of_gt after]
    have slot := cell_slot atU valid.1
    have sel : label T X (u ++ [true]) = .slot e.yes := by simp [label,slot,letter,test]
    have path := mark_path (X := X) live valid (via_slot slot valid) a
    simp only [dest,ns,↓reduceIte] at path
    exact .step (force lab (fun _ => .turn) (by intros; cases ‹Rule ..›; simp))
      (.step (force sel (fun _ => .main) (by intros; cases ‹Rule ..›; simp)) path)
  | succ n ih =>
    have lt : h < T.len r := Nat.lt_of_le_of_lt le valid.1
    have lab : label T X u = .pass := by
      simp [label,atU,letter,lt,test,show ¬h < p by omega,show h ≠ p by omega,
        show h ≠ e.slot by omega]
    exact .step (force lab (fun _ => .pass) (by intros; cases ‹Rule ..›; simp))
      (ih (cell_main atU lt) (by omega) (by omega) (by omega))

theorem side_valid {f y hi a : Bool} {o : Op}
    (lt : h < T.len r) (late : f = true → 0 < h) (move : Side a f hi y o) :
    Valid T r ⟨y,h⟩ := by
  refine ⟨lt,?_⟩
  cases move with
  | pay => simp
  | skip fr _ _ | reset fr => exact fun _ => late fr

end Cost.Row.Binary
