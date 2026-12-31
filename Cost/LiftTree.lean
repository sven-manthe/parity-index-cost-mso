import Cost.TestWrite
import Index.Common

/-! A single tree move contains a legal table row and both outputs of
the causal word resolver. There is no need to compute history ranks. -/
namespace Cost.Multi.Game
open Index Index.Round Index.Factor Index.Sharp

variable {l : Nat} (G : Game l)
def check (x : Fin l) (r : G.Row) : Bool :=
  G.memories.elems.all fun m => decide (∀ q a, G.enabled x q a = true →
    (∃ d, G.offered x q a d = true) → G.offered x q a (r q m a).1 = true)

theorem check_iff {x : Fin l} {r : G.Row} :
    G.check x r = true ↔ ∀ q m a, G.enabled x q a = true →
      (∃ d, G.offered x q a d = true) → G.offered x q a (r q m a).1 = true := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h q m a => h m (G.memories.covers m) q a,fun h m _ q => h q m⟩

abbrev Choice (S : SWord G.symbols.Id) := G.Row × S.Out × S.Out

def pick {X : Type} (x : X × X) (d : Bool) : X := if d then x.2 else x.1

def tree (S : SWord G.symbols.Id) : STree l where
  Q := Fin S.states
  C := Fin S.counters
  M := G.Choice S
  states := .fin _
  counters := .fin _
  moves := G.rows.prod ((Listing.fin _).prod (Listing.fin _))
  stateEq := inferInstance
  start := S.start
  legal q x m d := G.check x m.1 && S.legal q (G.symbols.code (x,m.1,d)) (pick m.2 d)
  next q x m d := S.next q (G.symbols.code (x,m.1,d)) (pick m.2 d)
  priority q x m d := S.priority q (G.symbols.code (x,m.1,d)) (pick m.2 d)
  action q x m d c := S.action q (G.symbols.code (x,m.1,d)) (pick m.2 d) c

variable {G}
def encoded (t : InputTree l) (T : G.Table) (δ : Word.Ray) :=
  fun i => G.symbols.code (input t T δ i)

theorem encoded_iff {t : InputTree l} {T : G.Table} {δ : Word.Ray} {mark : G.Marks} {h : Nat} :
    ((tester mark).tabulate G.symbols).machine.low (encoded t T δ) h ↔
      (tester mark).low (input t T δ) h := by
  simp only [BWord.tabulate_low,encoded,Listing.read_code]

def toTable {S : SWord G.symbols.Id} (ρ : List Bool → G.Choice S) : G.Table :=
  fun p => (ρ p).1

theorem ray_iff (S : SWord G.symbols.Id) (t : InputTree l)
    (ρ : List Bool → G.Choice S) (δ : Word.Ray) (k : Nat) :
    (G.tree S).rayHigh t ρ δ k ↔
      (∀ i, G.check (t (Odd.pref δ i)) (ρ (Odd.pref δ i)).1 = true) ∧
      S.high (encoded t (toTable (G := G) ρ) δ)
        (fun j => pick (ρ (Odd.pref δ j)).2 (δ j)) k := by
  have eq (i : Nat) : (G.tree S).rayState t ρ δ i =
      S.state (encoded t (toTable (G := G) ρ) δ)
        (fun j => pick (ρ (Odd.pref δ j)).2 (δ j)) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact congrArg (fun q => S.next q (encoded t (toTable (G := G) ρ) δ i)
        (pick (ρ (Odd.pref δ i)).2 (δ i))) ih
  unfold STree.rayHigh SWord.high
  rw [funext eq]
  simp only [tree,Bool.and_eq_true]
  constructor
  · rintro ⟨leg,par,checks⟩
    exact ⟨fun i => (leg i).1,fun i => (leg i).2,par,checks⟩
  · rintro ⟨row,leg,par,checks⟩
    exact ⟨fun i => ⟨row i,leg i⟩,par,checks⟩

theorem valid_of_run (S : SWord G.symbols.Id) (t : InputTree l)
    (ρ : List Bool → G.Choice S) {k : Nat} (high : ∀ δ, (G.tree S).rayHigh t ρ δ k) :
    G.Valid t (toTable (G := G) ρ) := by
  rintro ⟨u,q⟩ m a en has
  let δ : Word.Ray := fun i => u[i]?.getD false
  have eq : Odd.pref δ u.length = u := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [δ,hj]
  have ok := ((ray_iff (G := G) S t ρ δ k).mp (high δ)).1 u.length
  rw [eq] at ok
  exact (G.check_iff).mp ok q m a en has

def history (t : InputTree l) (T : G.Table) (a : List Bool) :=
  (List.range a.length).map fun i =>
    G.symbols.code (letter t T (a.take i) (a[i]?.getD false))

theorem history_eq (t : InputTree l) (T : G.Table) (δ : Word.Ray) (n : Nat) :
    history t T (Odd.pref δ n) = Odd.pref (encoded t T δ) n := by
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


def tab (mark : G.Marks) := (tester mark).tabulate G.symbols
def word (mark : G.Marks) := (model (tab mark)).machine.toWord
def translate (mark : G.Marks) := G.tree (word mark)

def up (mark : G.Marks) (b : Nat) := (model (tab mark)).bound b
def down (mark : G.Marks) (k : Nat) := G.cost ((model (tab mark)).threshold k)

variable {mark : G.Marks} {t : InputTree l} {k b : Nat}

theorem exclude (win : G.Low t mark b) : ¬ (translate mark).high t (up mark b) := by
  rintro ⟨ρ,high⟩
  let T := toTable (G := G) ρ
  obtain ⟨p,m,cheap⟩ := (G.sandwich t mark b).1 win T (valid_of_run (G := G) _ t ρ high)
  obtain ⟨δ,path⟩ := from_play m cheap
  let M := model (tab mark)
  have out := ((ray_iff (G := G) (word mark) t ρ δ _).mp (high δ)).2
  obtain ⟨v,q,z,p,tr,_,good⟩ := M.machine.decode (encoded t T δ)
    (fun j => pick (ρ (Odd.pref δ j)).2 (δ j))
  obtain ⟨ok,par⟩ := (good _).mp out
  exact M.exclude b _ v q z p tr ok par (encoded_iff.mpr path)

theorem produce (lose : ¬ G.Low t mark (down mark k)) : (translate mark).high t k := by
  let M := model (tab mark)
  obtain ⟨T,ok,spoil⟩ := G.simultaneous t (M.threshold k)
  let σ := M.machine.resolver k
  let choices a d := σ (history t T a) (G.symbols.code (letter t T a d))
  let ρ : List Bool → G.Choice (word mark) := fun a => (T a,choices a false,choices a true)
  have same (δ) : encoded t (toTable (G := G) ρ) δ = encoded t T δ := rfl
  refine ⟨ρ,fun δ => (ray_iff (G := G) (word mark) t ρ δ k).mpr ⟨?_,?_⟩⟩
  · intro i
    exact G.check_iff.mpr (fun q m => ok (Odd.pref δ i,q) m)
  · have large : ¬ (tab mark).machine.low (encoded t T δ) (M.threshold k) := by
      intro low
      obtain ⟨p,m,cheap⟩ := to_play (mark := mark) (T := T) (δ := δ) (t := t) (encoded_iff.mp low)
      exact spoil p (fun w => lose ⟨p,m,w⟩) cheap
    have moveEq : (fun i => pick (ρ (Odd.pref δ i)).2 (δ i)) =
        fun i => σ (Odd.pref (encoded t T δ) i) (encoded t T δ i) := by
      funext i
      unfold ρ choices
      dsimp only
      rw [history_eq]
      cases h : δ i <;> simp [pick,encoded,input,h] <;> rfl
    rw [same,moveEq]
    exact M.resolve k _ large

theorem bounds (mark : G.Marks) :
    (∀ b t, G.Low t mark b → ¬ (translate mark).high t (up mark b)) ∧
    (∀ k t, ¬ (translate mark).high t k → G.Low t mark (down mark k)) :=
  ⟨fun _ _ => exclude,fun _ _ h => Classical.byContradiction fun no => h (produce no)⟩

end Cost.Multi.Game
