import Cost.ProjectionGamePath
import Index.TreeCost

set_option maxHeartbeats 500000

namespace Cost.Projection.GameWord
open Index Index.Round Index.Sharp Index.Factor
open Cost.Game
variable (G : Cost.Game) (root : Fin G.states)

def validRow (x : Fin G.letters) (row : Row G) : Bool :=
  !(B.test _ (.fin _) (fun a =>
    B.test _ (.fin _) (fun m =>
      G.enabled x a m && replyExists G (x,row,false) a m && !G.offered x a m (row a m))))

theorem validRow_iff {x : Fin G.letters} {row : Row G} :
    validRow G x row = true ↔ ∀ a m,
      G.enabled x a m = true → (∃ r, G.offered x a m r = true) →
      G.offered x a m (row a m) = true := by
  simp [validRow,replyExists,B.test,Listing.fin,not_and]

def word := Buchi (table G root)

abbrev LiftMove (S : SWord (alphabet G).Id) := Row G × (S.Out × S.Out)
abbrev TreeMove := LiftMove G (word G root)

def byDir {X : Type} (x : X × X) (d : Bool) : X := if d then x.2 else x.1

def lift (S : SWord (alphabet G).Id) : STree G.letters where
  Q := Fin S.states
  C := Fin S.counters
  M := LiftMove G S
  states := .fin _
  counters := .fin _
  moves := (rows G).prod ((Listing.fin _).prod (Listing.fin _))
  stateEq := inferInstance
  start := S.start
  legal q x m d := validRow G x m.1 &&
    S.legal q ((alphabet G).code (x,m.1,d)) (byDir m.2 d)
  next q x m d := S.next q ((alphabet G).code (x,m.1,d)) (byDir m.2 d)
  priority q x m d := S.priority q ((alphabet G).code (x,m.1,d)) (byDir m.2 d)
  action q x m d c := S.action q ((alphabet G).code (x,m.1,d)) (byDir m.2 d) c

def tree := lift G (word G root)

theorem lift_priority (S : SWord (alphabet G).Id)
    (q : (lift G S).Q) (x : Fin G.letters) (m : (lift G S).M) (d : Bool) :
    (lift G S).priority q x m d =
      S.priority q ((alphabet G).code (x,m.1,d)) (byDir m.2 d) := rfl

theorem lift_priorities (S : SWord (alphabet G).Id)
    (bounds : ∀ q x u, let pr := S.priority q x u; pr = 1 ∨ pr = 2)
    (q : (lift G S).Q) (x : Fin G.letters) (m : (lift G S).M) (d : Bool) :
    let pr := (lift G S).priority q x m d
    pr = 1 ∨ pr = 2 := bounds q ((alphabet G).code (x,m.1,d)) (byDir m.2 d)

theorem tree_priorities :
    ∀ (q : (tree G root).Q) (x : Fin G.letters) (m : (tree G root).M) (d : Bool),
      let pr := (tree G root).priority q x m d
      pr = 1 ∨ pr = 2 :=
  lift_priorities G (word G root) (buchi_priorities (T := table G root))

def treeTable {S : SWord (alphabet G).Id} (ρ : List Bool → LiftMove G S) : G.Table :=
  ⟨fun p a => (ρ p.1).1 p.2 a,fun _ _ => false⟩

def encodedInput (t : G.Tree) (T : G.Table) (δ : Nat → Bool) :=
  fun i => (alphabet G).code (input G t T δ i)

variable {root}
private theorem rayState_eq (S : SWord (alphabet G).Id)
    (t : G.Tree) (ρ : List Bool → LiftMove G S) (δ : Nat → Bool) (i : Nat) :
    (lift G S).rayState t ρ δ i =
      S.state (encodedInput G t (treeTable G ρ) δ)
        (fun j => byDir (ρ (Odd.pref δ j)).2 (δ j)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let x := encodedInput G t (treeTable G ρ) δ i
    let u := byDir (ρ (Odd.pref δ i)).2 (δ i)
    exact congrArg (fun q => S.next q x u) ih

theorem ray_iff (S : SWord (alphabet G).Id) (t : G.Tree)
    (ρ : List Bool → LiftMove G S) (δ : Nat → Bool) (k : Nat) :
    (lift G S).rayHigh t ρ δ k ↔
      (∀ i, validRow G (t (Odd.pref δ i)) (ρ (Odd.pref δ i)).1 = true) ∧
      S.high (encodedInput G t (treeTable G ρ) δ)
        (fun j => byDir (ρ (Odd.pref δ j)).2 (δ j)) k := by
  unfold STree.rayHigh SWord.high
  have eq := funext (rayState_eq G S t ρ δ)
  rw [eq]
  simp only [lift,Bool.and_eq_true]
  constructor
  · rintro ⟨leg,par,checks⟩
    exact ⟨fun i => (leg i).1,fun i => (leg i).2,par,checks⟩
  · rintro ⟨row,leg,par,checks⟩
    exact ⟨fun i => ⟨row i,leg i⟩,par,checks⟩

private theorem address_ray (a : List Bool) : ∃ δ : Nat → Bool, Odd.pref δ a.length = a := by
  refine ⟨fun i => a[i]!,?_⟩
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [hj]

private theorem table_valid (t : G.Tree) (ρ : List Bool → TreeMove G root) {k : Nat}
    (high : ∀ δ, (tree G root).rayHigh t ρ δ k) :
    Valid t (treeTable G ρ) := by
  rintro ⟨r,a⟩ m leg exists_reply
  obtain ⟨δ,pref⟩ := address_ray r
  have check := ((ray_iff G (word G root) t ρ δ k).mp (high δ)).1 r.length
  rw [pref] at check
  exact (validRow_iff G).mp check a m leg exists_reply

def history (t : G.Tree) (T : G.Table) (a : List Bool) :=
  (List.range a.length).map fun i =>
    (alphabet G).code (letterAt G t T (a.take i) (a[i]?.getD false))

private theorem history_eq (t : G.Tree) (T : G.Table) (δ : Nat → Bool) (n : Nat) :
    history G t T (Odd.pref δ n) = Odd.pref (encodedInput G t T δ) n := by
  unfold history
  rw [show (Odd.pref δ n).length = n by simp [Odd.pref]]
  apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  have take : (Odd.pref δ n).take j = Odd.pref δ j := by
    simp [Odd.pref,← List.map_take,List.take_range,Nat.min_eq_left (Nat.le_of_lt lt)]
  have dir : (Odd.pref δ n)[j]? = some (δ j) := by
    rw [List.getElem?_eq_getElem (by simp [Odd.pref,lt])]
    simp [Odd.pref]
  rw [take,dir]
  rfl

variable (root)
def up (b : Nat) := B.bound (table G root) b
def down (k : Nat) := prefixBound (table G root) k

/-- Winning the private cost game at cap b excludes every tree run
checking above the upward correction. -/
theorem exclude {t : G.Tree} {b : Nat} (win : Wins t b ([],root)) :
    ¬ (tree G root).high t (up G root b) := by
  rintro ⟨ρ,high⟩
  let T := treeTable G ρ
  have cheap := wins_cheap win (table_valid G t ρ high)
  obtain ⟨δ,path⟩ := cheap_to_quiet cheap
  have low := (quiet_tabulate G root (input G t T δ) b).mpr path
  have no := (buchi_word (table_zero G root)).1 b _ low
  exact no ⟨_,((ray_iff G (word G root) t ρ δ _).mp (high δ)).2⟩

/-- A losing cap has one marked-free table defeating every branch;
apply the causal Büchi resolver coherently by binary address. -/
theorem produce {t : G.Tree} {k : Nat} (lose : ¬ Wins t (down G root k) ([],root)) :
    (tree G root).high t k := by
  obtain ⟨T,ok,no⟩ : ∃ T : G.Table, Valid t T ∧ ¬ Cheap t T ([],root) (down G root k) := by
    apply Classical.byContradiction
    intro noTable
    apply lose
    apply plain_iff.mpr
    intro T ok
    exact Classical.byContradiction (fun no => noTable ⟨T,ok,no⟩)
  let σ := (monitor (table G root)).resolver k
  let choices a d := σ (history G t T a) ((alphabet G).code (letterAt G t T a d))
  let ρ : List Bool → TreeMove G root :=
    fun a => ((fun q m => T.reply (a,q) m),(choices a false,choices a true))
  have inputEq (δ : Nat → Bool) :
      encodedInput G t (treeTable G ρ) δ = encodedInput G t T δ := rfl
  refine ⟨ρ,fun δ => (ray_iff G (word G root) t ρ δ k).mpr ⟨?_,?_⟩⟩
  · intro i
    exact (validRow_iff G).mpr (fun a m => ok (Odd.pref δ i,a) m)
  · have large : ¬ QuietLow (table G root) (encodedInput G t T δ) (down G root k) :=
      fun low => no (quiet_to_cheap ((quiet_tabulate G root _ _).mp low))
    have score := (buchi_word (table_zero G root)).2 k _ large
    have moveEq : (fun i => byDir (ρ (Odd.pref δ i)).2 (δ i)) =
        fun i => σ (Odd.pref (encodedInput G t T δ) i) (encodedInput G t T δ i) := by
      funext i
      unfold ρ choices
      dsimp only
      rw [history_eq]
      cases h : δ i <;> simp [byDir,encodedInput,input,h] <;> rfl
    rw [inputEq,moveEq]
    exact score

/-- The private game at any cap is sandwiched by a single finite
nondeterministic S-Büchi tree machine, uniformly on all joint input trees. -/
theorem game_buchi :
    (∀ b t, Wins t b ([],root) → ¬ (tree G root).high t (up G root b)) ∧
    (∀ k t, ¬ (tree G root).high t k → Wins t (down G root k) ([],root)) :=
  ⟨fun _ _ win => exclude G root win,
    fun _ _ low => Classical.byContradiction (fun lose => low (produce G root lose))⟩

end Cost.Projection.GameWord
