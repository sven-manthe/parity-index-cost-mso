import Cost.Polynomial

/-! Ordinary nondeterministic B-tree machines. Run choices and all
counter values live at addresses. A move determines both children. -/
namespace Cost
open Index Index.Round Index.Factor
open Multi

structure BTree (l : Nat) where
  states : Nat
  actions : Nat
  digits : Nat
  pairs : Nat
  initial : Fin states → Bool
  enabled : Fin l → Fin states → Fin actions → Bool
  target : Fin l → Fin states → Fin actions → Bool → Fin states
  color : Fin l → Fin states → Fin actions → Bool → Fin (2*(pairs+1))
  ops : Fin l → Fin states → Fin actions → Bool → Counter.Ops (Fin digits)

namespace BTree
variable {l : Nat} (B : BTree l)
abbrev Q := Fin B.states
abbrev U := Fin B.actions
abbrev C := Fin B.digits
abbrev Priority := Fin (2*(B.pairs+1))

structure Run (t : InputTree l) (b : Nat) where
  q : Addr → B.Q
  a : Addr → B.U
  count : Addr → B.C → Nat
  init : B.initial (q []) = true
  zero : count [] = fun _ => 0
  legal : ∀ u, B.enabled (t u) (q u) (a u) = true
  step : ∀ u d, q (u++[d]) = B.target (t u) (q u) (a u) d
  update : ∀ u d, count (u++[d]) = Counter.act (B.ops (t u) (q u) (a u) d) (count u)
  cap : ∀ u c, count u c ≤ b
  parity : ∀ δ : Word.Ray, MaxEven (fun i =>
    let u := Odd.pref δ i
    (B.color (t u) (q u) (a u) (δ i)).val)

def low (t : InputTree l) (b : Nat) := Nonempty (B.Run t b)

def dir (d : Fin 2) := d == 1
def reply (d : Bool) : Fin 2 := if d then 1 else 0
@[simp] theorem direction (d : Bool) : dir (reply d) = d := by cases d <;> rfl

def game : Multi.Game l where
  states := B.states
  actions := B.actions
  digits := B.digits
  pairs := B.pairs
  replies := 1
  enabled := B.enabled
  offered _ _ _ _ := true
  dir _ _ _ := dir
  target x q a d := B.target x q a (dir d)
  color x q a d := B.color x q a (dir d)
  ops x q a d := B.ops x q a (dir d)

variable {B} {t : InputTree l} {b : Nat}

theorem extend (s : Nat → Addr) (d : Word.Ray) (step : ∀ i, s (i+1) = s i ++ [d i]) :
    ∃ (δ : Word.Ray) (n : Nat), ∀ i, Odd.pref δ (n+i) = s i ∧ δ (n+i) = d i := by
  let n := (s 0).length
  let δ : Word.Ray := fun i => if i < n then (s 0)[i]?.getD false else d (i-n)
  have base : Odd.pref δ n = s 0 := by
    apply List.ext_getElem (by simp [n])
    intro j lt ht
    simp [δ,n,ht]
  have atD (i) : δ (n+i) = d i := by simp [δ,show ¬ n+i < n by omega]
  refine ⟨δ,n,fun i => ⟨?_,atD i⟩⟩
  induction i with
  | zero => exact base
  | succ i ih => rw [← Nat.add_assoc,Odd.pref_succ,ih,atD,step i]

theorem Run.wins (R : B.Run t b) : B.game.Wins t b ([],R.q []) := by
  let S := Addr × B.Priority
  let v (s : S) : B.game.V B.game.Counts := ((s.1,R.q s.1),s.2,R.count s.1)
  let f (s : S) (d : Fin 2) : S :=
    (s.1++[dir d],B.color (t s.1) (R.q s.1) (R.a s.1) (dir d))
  refine ⟨⟨S,v,fun s => R.a s.1,f,fun s => ⟨R.cap s.1,R.legal s.1⟩,fun _ _ _ => trivial,?_,?_⟩,
    ([],⟨0,by omega⟩),?_⟩
  · intro s d _
    exact Prod.ext (Prod.ext rfl (R.step s.1 (dir d))) (Prod.ext rfl (R.update s.1 (dir d)))
  · intro s d _ st _
    obtain ⟨δ,n,h⟩ := extend (fun i => (s i).1) (fun i => dir (d i))
      (fun i => congrArg Prod.fst (st i))
    apply (Multi.shift 1 (q := fun i => (B.color (t (s i).1) (R.q (s i).1)
        (R.a (s i).1) (dir (d i))).val) ?_).mpr
    · apply (Multi.shift n ?_).mp (R.parity δ)
      intro i
      rw [(h i).1,(h i).2]
    · intro i
      change (s (1+i)).2.val = _
      rw [Nat.add_comm 1 i,st i]
  · exact Prod.ext rfl (Prod.ext rfl R.zero)

theorem run_of_wins {q : B.Q} (first : B.initial q = true) (win : B.game.Wins t b ([],q)) :
    B.low t b := by
  obtain ⟨P,x,init⟩ := win
  let f (u : Addr) := u.foldl (fun s d => P.update s (reply d)) x
  have move (u : Addr) (d : Bool) : f (u++[d]) = P.update (f u) (reply d) := by
    simp [f,List.foldl_append]
  let v (u : Addr) : B.game.V B.game.Counts := P.pos (f u)
  have root : v [] = B.game.start ([],q) (fun _ => 0) := init
  have edge (u : Addr) (d : Bool) :
      v (u++[d]) = Multi.Game.advance t (B.game.original b) (v u) (P.play (f u)) (reply d) := by
    unfold v
    rw [move]
    exact P.step _ _ (fun h => h rfl)
  have loc (u : Addr) : (v u).1.1 = u := by
    induction u using Labeling.snocInd with
    | nil => rw [root]; rfl
    | snoc u d ih =>
      rw [edge]
      change (v u).1.1 ++ [dir (reply d)] = _
      rw [ih,direction]
  refine ⟨⟨fun u => (v u).1.2,fun u => P.play (f u),fun u => (v u).2.2,?_,?_,?_,?_,?_,
    fun u => (P.legal (f u)).1,?_⟩⟩
  · rw [root]; exact first
  · rw [root]; rfl
  · intro u
    have e : B.enabled (t (v u).1.1) (v u).1.2 (P.play (f u)) = true := (P.legal _).2
    rwa [loc] at e
  · intro u d
    rw [edge]
    change B.target (t (v u).1.1) _ _ (dir (reply d)) = _
    rw [loc,direction]
  · intro u d
    rw [edge]
    change Counter.act (B.ops (t (v u).1.1) _ _ (dir (reply d))) _ = _
    rw [loc,direction]
  · intro δ
    have par := P.inf (fun i => f (Odd.pref δ i)) (fun i => reply (δ i))
      (fun _ h => h rfl) (fun i => by rw [Odd.pref_succ,move]) false
    apply (Multi.shift (p := fun i => (v (Odd.pref δ i)).2.1.val) 1 ?_).mp par
    intro i
    rw [Nat.add_comm 1 i,Odd.pref_succ,edge]
    change (B.color (t (v _).1.1) _ _ (dir (reply (δ i)))).val = _
    rw [loc,direction]

theorem low_iff : B.low t b ↔ ∃ q, B.initial q = true ∧ B.game.Wins t b ([],q) :=
  ⟨fun ⟨R⟩ => ⟨_,R.init,R.wins⟩,fun ⟨_,i,h⟩ => run_of_wins i h⟩

end BTree
end Cost
