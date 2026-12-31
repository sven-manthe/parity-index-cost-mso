import Cost.Parse
import Cost.PilotVariable

/-! A bounded parse table for the literal first-order constructor codes.
Each cell records the canonical number of the decoded term and its two
free-variable bits. -/
namespace Cost.Computation
open Pilot Index Pilot.Games
open Cost.Machine.Shape.Five
open Cost.Syntax

variable {X : Type 1} {e : X → Store} {n : Nat}

theorem head_le (z : Nat) : head z ≤ z := by
  by_cases hp : ∃ a b, z = pair a b
  · obtain ⟨a,b,rfl⟩ := hp
    rw [head,select_pair]
    exact Nat.le_of_lt (pair_bounds a b).1
  · unfold head select
    rw [(total_zero ..).mpr]
    · exact Nat.zero_le _
    · intro a ha
      apply (total_zero ..).mpr
      intro b hb
      simp [show z ≠ pair a b from fun eq => hp ⟨a,b,eq⟩]

theorem tail_le (z : Nat) : tail z ≤ z := by
  by_cases hp : ∃ a b, z = pair a b
  · obtain ⟨a,b,rfl⟩ := hp
    rw [tail,select_pair]
    exact Nat.le_of_lt (pair_bounds a b).2
  · unfold tail select
    rw [(total_zero ..).mpr]
    · exact Nat.zero_le _
    · intro a ha
      apply (total_zero ..).mpr
      intro b hb
      simp [show z ≠ pair a b from fun eq => hp ⟨a,b,eq⟩]

theorem tabulate (w : X → Nat) (hw : Builds e n w) (f : X → Nat → Nat)
    (step : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ a : Y → Nat, Builds d m a → Builds d m (fun y => f (p y) (a y))) :
    Builds e n (fun x => pack ((List.range (w x)).map (f x))) := by
  apply maps _ (fun _ => id) f
  · exact (range hw).congr (by intro x; simp)
  · exact step

def parseRecord (f : FO) :=
  pair f.number (pair (Parse.free false f).toNat (Parse.free true f).toNat)

private def recordBase := parseRecord (.member .input false)

private def getRecord (t z : Nat) := priority t z
def isOne (z : Nat) : Bool := decide (z = 1)

private def parseCell (t z : Nat) :=
  let v := tail z
  let a := head v
  let b := tail v
  let A := getRecord t v
  let B := getRecord t a
  let C := getRecord t b
  if head z = 0 then pair (pair 0 (pair (min a 4) (isOne b).toNat))
      (pair (!isOne b).toNat (isOne b).toNat)
  else if head z = 1 then
    let x := isOne (head b)
    let y := isOne (tail b)
    pair (pair 1 (pair (isOne a).toNat (pair x.toNat y.toNat)))
      (pair (!x || !y).toNat (x || y).toNat)
  else if head z = 2 then pair (pair 2 (head A)) (tail A)
  else if head z = 3 then pair (pair 3 (pair (head B) (head C)))
      (pair (max (head (tail B)) (head (tail C))) (max (tail (tail B)) (tail (tail C))))
  else pair (pair 4 (pair (isOne a).toNat (head C)))
      (pair (if isOne a then head (tail C) else 0) (if isOne a then 0 else tail (tail C)))

theorem isOne_build {f : X → Nat} (hf : Builds e n f) : Tests e n (fun x => isOne (f x)) :=
  hf.equal (constant 1)

theorem choose_build {b : X → Bool} {f g : X → Nat}
    (hb : Tests e n b) (hf : Builds e n f) (hg : Builds e n g) :
    Builds e n (fun x => if b x then f x else g x) := by
  apply ((hb.mul hf).add (hb.neg.mul hg)).congr
  intro x
  cases h : b x <;> simp [h]

theorem choose_eq_build {z f g : X → Nat} (hz : Builds e n z) (j : Nat)
    (hf : Builds e n f) (hg : Builds e n g) :
    Builds e n (fun x => if z x = j then f x else g x) :=
  (choose_build (hz.equal (constant j)) hf hg).congr (by intro x; simp)

private theorem parseCell_build {t z : X → Nat} (ht : Builds e n t) (hz : Builds e n z) :
    Builds e n (fun x => parseCell (t x) (z x)) := by
  unfold parseCell getRecord
  have v := hz.tail
  have a := v.head
  have b := v.tail
  have A := ht.atIndex v
  have B := ht.atIndex a
  have C := ht.atIndex b
  have amin : Builds e n (fun x => min (head (tail (z x))) 4) := by
    apply (a.sub (a.sub (constant 4))).congr
    intro x
    omega
  have bx := isOne_build b
  have x := isOne_build b.head
  have y := isOne_build b.tail
  have ax := isOne_build a
  apply choose_eq_build hz.head 0
  · exact ((constant 0).pair (amin.pair bx)).pair (bx.neg.pair bx)
  apply choose_eq_build hz.head 1
  · exact ((constant 1).pair (ax.pair (x.pair y))).pair ((x.neg.either y.neg).pair (x.either y))
  apply choose_eq_build hz.head 2
  · exact ((constant 2).pair A.head).pair A.tail
  apply choose_eq_build hz.head 3
  · exact ((constant 3).pair (B.head.pair C.head)).pair
      ((B.tail.head.max C.tail.head).pair (B.tail.tail.max C.tail.tail))
  exact ((constant 4).pair (ax.pair C.head)).pair
    ((choose_build ax C.tail.head (constant 0)).pair (choose_build ax (constant 0) C.tail.tail))

private def parseStage (w : Nat) (k : Nat) :=
  pack ((List.range w).map (fun z => parseRecord (Parse.read k z)))

private theorem get_parseStage {w k z : Nat} (le : z < w) :
    getRecord (parseStage w k) z = parseRecord (Parse.read k z) := by
  unfold getRecord parseStage
  rw [priority_eq _ _ (by simpa using le),List.getElem_map,List.getElem_range]

theorem nameCode (n : Nat) : (Parse.name n).number = min n 4 := by
  obtain _|_|_|_|n := n <;> simp [Parse.name,Name.number] <;> omega

private theorem orMax (a b : Bool) : (a || b).toNat = max a.toNat b.toNat := by
  cases a <;> cases b <;> decide

private theorem parseCell_correct {w k z : Nat} (le : z < w) :
    parseCell (parseStage w k) z = parseRecord (Parse.read (k+1) z) := by
  have v : tail z < w := Nat.lt_of_le_of_lt (tail_le z) le
  have a : head (tail z) < w := Nat.lt_of_le_of_lt (head_le _) v
  have b : tail (tail z) < w := Nat.lt_of_le_of_lt (tail_le _) v
  unfold parseCell Parse.read
  dsimp only
  rw [get_parseStage v,get_parseStage a,get_parseStage b]
  obtain _|_|_|_|j := head z
  · cases e : Parse.bit (tail (tail z)) <;>
      simp [parseRecord,FO.number,nameCode,Parse.free,isOne,Parse.bit] at e ⊢
    all_goals simp [e]
  · change _ = parseRecord (.successor _ _ _)
    cases e : isOne (head (tail z)) <;>
      cases f : isOne (head (tail (tail z))) <;>
      cases g : isOne (tail (tail (tail z))) <;>
      simp [parseRecord,FO.number,Parse.free,e,f,g,show Parse.bit = isOne from rfl]
  · simp [parseRecord,FO.number,Parse.free]
  · simp [parseRecord,FO.number,Parse.free,orMax]
  · change _ = parseRecord (.ex _ _)
    cases e : isOne (head (tail z)) <;>
      simp [parseRecord,FO.number,Parse.free,e,show Parse.bit = isOne from rfl]

theorem parseRecord_build {z : X → Nat} (hz : Builds e n z) :
    Builds e n (fun x => parseRecord (Parse.parse (z x))) := by
  have stages : Builds e n (fun x => parseStage (z x+1) (z x)) := by
    apply bounded (fun x k => parseStage (z x+1) k) hz
    · exact tabulate _ hz.succ (fun _ _ => recordBase) (fun _ _ _ _ => constant _)
    · intro k hk
      have lim := (iter_access (g := z) hk (fun x j => parseStage (z x+1) j) hz).succ
      have acc := iter_acc (e := e) (n := n) (g := z) k (fun x j => parseStage (z x+1) j)
      apply (tabulate _ lim (fun x j => parseCell (parseStage (z x.1+1) x.2.1.val) j)
        (fun _ h _ a => parseCell_build (h acc) a)).congr
      intro y
      unfold parseStage
      congr 1
      apply List.map_congr_left
      intro j hj
      exact parseCell_correct (List.mem_range.mp hj)
  exact (stages.atIndex hz).congr (by
    intro x
    exact get_parseStage (Nat.lt_succ_self _))

theorem parse_valid {z : X → Nat} (hz : Builds e n z) :
    Tests e n (fun x => Parse.valid (z x)) := by
  have p := parseRecord_build hz
  have closed := (p.tail.head.max p.tail.tail).equal (constant 0)
  apply (closed.both (p.head.equal hz)).congr
  intro x
  simp only [parseRecord,head,tail,select_pair,Parse.valid,Parse.closed]
  cases Parse.free false (Parse.parse (z x)) <;> cases Parse.free true (Parse.parse (z x)) <;> simp

end Cost.Computation
