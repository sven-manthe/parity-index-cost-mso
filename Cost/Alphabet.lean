import Cost.Expansion
import Index.CostMachines

/-! A single finite interpreter for every width and every column
alphabet. A move is one bit. At a frozen digit both bits denote the
same lower move. Reply tokens encode direction, next state and action. -/
namespace Cost.Row.Binary
open Index

inductive Letter where
  | start | test | length | pay | done
  | digit (last exceptional : Bool)
  | pass | turn | slot (yes : Bool) | mark
deriving DecidableEq, Inhabited

inductive St where
  | start | count
  | row (a : Bool)
  | digit (a frozen : Bool)
  | route (a : Bool)
  | main (a : Bool)
  | side (a yes : Bool)
  | mark (a : Bool)
deriving DecidableEq, Inhabited

inductive Rule : Letter → St → Bool → Op → Bool → St → Prop
  | split {hi a} : Rule .start .start hi .skip false (.row a)
  | length {a hi} : Rule .length (.row a) hi .skip false .count
  | pay {hi} : Rule .pay .count hi .pay false .count
  | test {a hi} : Rule .test (.row a) hi .skip false (.digit a false)
  | more {a f hi o u} (move : Main false False a f hi u o) :
      Rule (.digit false false) (.digit a f) hi o false (.digit u (f || !hi))
  | last {exc a f hi o u} (move : Main true (exc = true) a f hi u o) :
      Rule (.digit true exc) (.digit a f) hi o false (.route u)
  | side {last exc a f hi o y u} (move : Side a f hi y o) :
      Rule (.digit last exc) (.digit a f) hi o true (.side u y)
  | pass {a hi} : Rule .pass (.route a) hi .skip false (.route a)
  | turn {a hi} : Rule .turn (.route a) hi .skip true (.main a)
  | main {a hi y} : Rule (.slot y) (.main a) hi .skip (!y) (.mark a)
  | via {a hi z y} : Rule (.slot z) (.side a y) hi .skip (!y) (.mark a)
  | mark {a hi} : Rule .mark (.mark a) hi .skip false (.row a)

def letters : Listing Letter :=
  ⟨[.start,.test,.length,.pay,.done,.digit false false,.digit false true,
    .digit true false,.digit true true,.pass,.turn,.slot false,.slot true,.mark],by
    intro l
    cases l <;> repeat' first | (rename_i a; cases a) | simp⟩

def states : Listing St :=
  ⟨[.start,.count,.row false,.row true,.digit false false,.digit false true,
    .digit true false,.digit true true,.route false,.route true,.main false,.main true,
    .side false false,.side false true,.side true false,.side true true,.mark false,.mark true],by
    intro l
    cases l <;> repeat' first | (rename_i a; cases a) | simp⟩

abbrev Token := Bool × St × Op

def tokens : Listing Token :=
  .prod .bool (states.prod ⟨[.skip,.pay,.reset],by intro o; cases o <;> simp⟩)

def enc {A : Type} [DecidableEq A] (l : Listing A) (x : A) : Fin l.elems.length :=
  ⟨l.elems.idxOf x,List.idxOf_lt_length_of_mem (l.covers x)⟩

def dec {A : Type} (l : Listing A) (i : Fin l.elems.length) : A := l.elems[i.val]

@[simp] theorem decode {A : Type} [DecidableEq A] (l : Listing A) (x : A) :
    dec l (enc l x) = x := List.getElem_idxOf _

def out (d : Fin (tokens.elems.length+1)) : Token :=
  if h : d.val < tokens.elems.length then dec tokens ⟨_,h⟩ else (false,.start,.skip)

theorem token (x : Token) : ∃ d, out d = x := by
  refine ⟨(enc tokens x).castSucc,?_⟩
  simp [out,(enc tokens x).isLt]

open Classical in
noncomputable def game : Cost.Game where
  letters := letters.elems.length
  states := states.elems.length
  moves := Listing.bool.elems.length
  replies := tokens.elems.length
  enabled := fun _ _ _ => true
  offered := fun l s a d => decide (Rule (dec letters l) (dec states s)
    (dec Listing.bool a) (out d).2.2 (out d).1 (out d).2.1)
  edge := fun _ _ _ d => ((out d).1,enc states (out d).2.1,(out d).2.2)

abbrev Address := List Bool

def pos (u : Address) (s : St) : game.Pos := (u,enc states s)
def read (a : game.Move) : Bool := dec Listing.bool a
def move (a : Bool) : game.Move := enc Listing.bool a
def code (l : Address → Letter) : game.Tree := fun u => enc letters (l u)

open Classical

variable {l : Address → Letter} {u : Address} {s : St} {a : game.Move}
  {o : Op} {p : game.Pos} {c : Letter} {b : Bool} {v : St}

theorem fires (label : l u = c) (rule : Rule c s (read a) o b v) :
    Fires (code l) (pos u s) a o (pos (u ++ [b]) v) := by
  obtain ⟨d,h⟩ := token (b,v,o)
  refine ⟨d,?_,?_,?_⟩
  · change decide (Rule (dec letters (enc letters (l u))) (dec states (enc states s))
      (read a) (out d).2.2 (out d).1 (out d).2.1) = true
    simpa [h,label] using rule
  · change (out d).2.2 = o
    rw [h]
  · change pos (u ++ [(out d).1]) (out d).2.1 = _
    rw [h]

theorem unfold_edge (label : l u = c) (edge : Fires (code l) (pos u s) a o p) :
    ∃ b v, Rule c s (read a) o b v ∧ p = pos (u ++ [b]) v := by
  obtain ⟨d,h,rfl,rfl⟩ := edge
  refine ⟨(out d).1,(out d).2.1,?_,rfl⟩
  change decide (Rule (dec letters (enc letters (l u))) (dec states (enc states s))
    (read a) (out d).2.2 (out d).1 (out d).2.1) = true at h
  change Rule c s (read a) (out d).2.2 (out d).1 (out d).2.1
  simpa [label] using h

theorem force (label : l u = c) (rule : ∀ a, Rule c s a o b v)
    (only : ∀ a x y z, Rule c s a x y z → x = o ∧ y = b ∧ z = v) :
    Forced (code l) (pos u s) o (pos (u ++ [b]) v) := by
  refine fun a => ⟨fires label (rule _),?_⟩
  intro o' q f
  obtain ⟨d,w,r,rfl⟩ := unfold_edge label f
  obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ _ r
  exact ⟨rfl,rfl⟩

theorem done (label : l u = .done) (s : St) : Finish (code l) (pos u s) 0 := by
  apply Finish.done
  intro a o q f
  obtain ⟨_,_,r,_⟩ := unfold_edge label f
  cases r

end Cost.Row.Binary
