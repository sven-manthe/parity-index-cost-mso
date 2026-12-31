import Cost.AlternatingDual

/-! A nondeterministic S machine is a special alternating S machine.
Each move determines two replies indexed by the children. A disabled
slot is included so the construction also handles empty move sets. -/
namespace Cost.AlternatingS
open Index Index.Factor
variable {l : Nat} (T : STree l)

def entries := T.states.prod ((Listing.fin l).prod (T.moves.prod Listing.bool))

def ceiling :=
  (0 :: (entries T).elems.map
    (fun p => T.priority p.1 p.2.1 p.2.2.1 p.2.2.2)).max (by simp)

def priority (q : T.Q) (x : Fin l) (m : T.M) (d : Bool) : Fin (ceiling T + 1) :=
  ⟨T.priority q x m d,by
    apply Nat.lt_succ_of_le
    unfold ceiling
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(q,x,m,d),(entries T).covers _,rfl⟩)⟩

abbrev Slot := Fin (T.moves.elems.length+1)

theorem slot_length : T.moves.elems.length+1 = T.moves.option.elems.length := by
  simp [Listing.option]

def slot (a : Slot T) := T.moves.option.read (a.cast (slot_length T))

theorem slot_onto (m : T.M) : ∃ a : Slot T, slot T a = some m := by
  obtain ⟨i,hi⟩ := T.moves.option.onto (some m)
  exact ⟨i.cast (slot_length T).symm,hi⟩

def embed : AlternatingS l where
  Q := T.Q
  D := Bool
  states := T.states
  replies := Listing.bool
  stateEq := T.stateEq
  root := T.start
  defaultD := false
  actions := T.moves.elems.length
  digits := T.counters.elems.length
  bound := ceiling T
  enabled x q a := (slot T a).elim false (fun m => T.legal q x m false && T.legal q x m true)
  offered _ _ _ _ := true
  dir _ _ _ d := d
  target x q a d := (slot T a).elim q (fun m => T.next q x m d)
  color x q a d := (slot T a).elim 0 (fun m => priority T q x m d)
  ops x q a d c := (slot T a).elim .hold (fun m => T.action q x m d (T.counters.read c))

abbrev Vertex := (Addr × T.Q) × Fin (ceiling T + 1) × (T.counters.Id → Nat)

variable (t : InputTree l) (a : Addr → Slot T)

def path (u : Addr) : Vertex T :=
  u.foldl (fun (v : Vertex T) (d : Bool) => (embed T).next t v (a v.1.1) d) (embed T).start

theorem path_edge (u : Addr) (d : Bool) :
    path T t a (u++[d]) = (embed T).next t (path T t a u) (a (path T t a u).1.1) d := by
  unfold path
  erw [List.foldl_append]
  rfl

theorem path_loc (u : Addr) : (path T t a u).1.1 = u := by
  induction u using Labeling.snocInd with
  | nil => rfl
  | snoc u d ih =>
    rw [path_edge]
    exact congrArg (fun x => x++[d]) ih

variable (ρ : Addr → T.M) (h : ∀ u, slot T (a u) = some (ρ u))

include h in
theorem path_step (u : Addr) (d : Bool) :
    let v := path T t a u
    path T t a (u++[d]) =
      ((u++[d],T.next v.1.2 (t u) (ρ u) d),priority T v.1.2 (t u) (ρ u) d,
        fun c => Sharp.advance (T.action v.1.2 (t u) (ρ u) d (T.counters.read c)) (v.2.2 c)) := by
  rw [path_edge]
  simp only [next,op,embed,path_loc,h]
  rfl

include h in
theorem follows (δ : Word.Ray) (n : Nat) :
    let q := T.rayState t ρ δ
    let u := Odd.pref δ
    (path T t a (u n)).1.2 = q n ∧ ∀ c, (path T t a (u n)).2.2 c =
      sCount (fun i => T.action (q i) (t (u i)) (ρ (u i)) (δ i) (T.counters.read c)) n := by
  dsimp only
  induction n with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [Odd.pref_succ,path_step T t a ρ h]
    dsimp only
    rw [ih.1]
    refine ⟨rfl,fun c => ?_⟩
    rw [ih.2,Sharp.Trans.sCount_step]

variable (k : Nat)

def good (u : Addr) (d : Bool) :=
  let v := path T t a u
  T.legal v.1.2 (t u) (ρ u) d = true ∧
    ∀ c, T.action v.1.2 (t u) (ρ u) d (T.counters.read c) = .checkReset → k < v.2.2 c

include h in
theorem ray_iff (δ : Word.Ray) :
    T.rayHigh t ρ δ k ↔
      (∀ i, good T t a ρ k (Odd.pref δ i) (δ i)) ∧
      MaxEven (fun i => (path T t a (Odd.pref δ i)).2.1.val) := by
  have eq := follows T t a ρ h δ
  have par : MaxEven (fun i => (path T t a (Odd.pref δ i)).2.1.val) ↔
      MaxEven (fun i => T.priority (T.rayState t ρ δ i)
        (t (Odd.pref δ i)) (ρ (Odd.pref δ i)) (δ i)) := by
    apply Multi.shift 1
    intro i
    rw [Nat.add_comm 1 i,Odd.pref_succ,path_step T t a ρ h]
    dsimp only [priority]
    rw [(eq i).1]
  constructor
  · rintro ⟨legal,even,checked⟩
    refine ⟨fun i => ⟨?_,?_⟩,par.mpr even⟩
    · rw [(eq i).1]
      exact legal i
    · intro c chk
      rw [(eq i).1] at chk
      rw [(eq i).2 c]
      exact checked _ i chk
  · rintro ⟨ok,even⟩
    refine ⟨fun i => ?_,par.mp even,fun c i chk => ?_⟩
    · have leg := (ok i).1
      rwa [(eq i).1] at leg
    · obtain ⟨j,rfl⟩ := T.counters.onto c
      have check := (ok i).2 j (by rwa [(eq i).1])
      rwa [(eq i).2 j] at check


include h in
theorem legal_iff_good (u : Addr) :
    ((embed T).board t).legal (path T t a u) (a u) ∧
      (∀ d, (embed T).large t k (path T t a u) (a u) d) ↔
      ∀ d, good T t a ρ k u d := by
  simp only [board,embed,h,path_loc,large,op,good,Option.elim_some,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h0,h1⟩,ok⟩ d
    refine ⟨?_,ok d⟩
    cases d
    · exact h0
    · exact h1
  · intro ok
    exact ⟨⟨(ok false).1,(ok true).1⟩,fun d => (ok d).2⟩

private theorem address_edge (u : Addr) (d : Bool) :
    ∃ δ : Word.Ray, Odd.pref δ u.length = u ∧ δ u.length = d := by
  let δ : Word.Ray := fun i => u[i]?.getD d
  refine ⟨δ,?_,by simp [δ]⟩
  apply List.ext_getElem (by simp [Odd.pref])
  intro i _ hi
  simp [Odd.pref,δ,List.getElem?_eq_getElem hi]

theorem embed_high (win : T.high t k) : (embed T).high t k := by
  obtain ⟨ρ,ok⟩ := win
  obtain ⟨a,h⟩ := Classical.axiomOfChoice (fun u => slot_onto T (ρ u))
  have rays (δ) := (ray_iff T t a ρ h k δ).mp (ok δ)
  have all (u : Addr) : ((embed T).board t).legal (path T t a u) (a u) ∧
      ∀ d, (embed T).large t k (path T t a u) (a u) d := by
    apply (legal_iff_good T t a ρ h k u).mpr
    intro d
    obtain ⟨δ,eq,dir⟩ := address_edge u d
    have chk := (rays δ).1 u.length
    rwa [eq,dir] at chk
  refine ⟨⟨Addr,path T t a,a,fun u (d : Bool) => u ++ [d],fun u => (all u).1,?_,?_,?_⟩,[],rfl⟩
  · intro u d stop
    exact False.elim (stop ⟨rfl,(all u).2 d⟩)
  · intro u d _
    erw [path_edge,path_loc]
    rfl
  · intro s d _ st _
    obtain ⟨δ,n,eq⟩ := BTree.extend s d st
    apply (Multi.shift n ?_).mp (rays δ).2
    intro i
    rw [(eq i).1]
    rfl

theorem high_of_embed (win : (embed T).high t k) : T.high t k := by
  obtain ⟨P,x,init⟩ := win
  let s (u : Addr) := u.foldl (fun y d => P.update y d) x
  let a (u : Addr) : Slot T := P.play (s u)
  have move (u : Addr) (d : Bool) : s (u++[d]) = P.update (s u) d := by
    unfold s
    erw [List.foldl_append]
    rfl
  have live (u : Addr) (d : Bool) :
      ¬ ((embed T).exits t k).stop (P.pos (s u)) (a u) d :=
    fun stop => P.done _ _ stop rfl
  have eq (u : Addr) : P.pos (s u) = path T t a u := by
    induction u using Labeling.snocInd with
    | nil => exact init
    | snoc u d ih =>
      rw [move,P.step _ _ (live u d),path_edge,path_loc]
      change (embed T).next t (P.pos (s u)) (a u) d = _
      rw [ih]
  have legal (u : Addr) : ((embed T).board t).legal (path T t a u) (a u) := by
    rw [← eq u]
    exact P.legal _
  have existsMove (u : Addr) : ∃ m, slot T (a u) = some m := by
    cases hm : slot T (a u) with
    | some m => exact ⟨m,rfl⟩
    | none =>
      have leg := legal u
      simp only [board,embed,hm] at leg
      contradiction
  obtain ⟨ρ,h⟩ := Classical.axiomOfChoice existsMove
  have all (u : Addr) : ∀ d, good T t a ρ k u d := by
    apply (legal_iff_good T t a ρ h k u).mp
    refine ⟨legal u,fun d => ?_⟩
    rw [← eq u]
    exact Classical.byContradiction (fun no => live u d (fun yes => no yes.2))
  refine ⟨ρ,fun δ => (ray_iff T t a ρ h k δ).mpr ⟨fun i => all _ _,?_⟩⟩
  have par := P.inf (fun i => s (Odd.pref δ i)) δ (fun i => live _ _)
    (fun i => by rw [Odd.pref_succ,move]) false
  simp only [← eq]
  exact par

theorem embed_iff : (embed T).high t k ↔ T.high t k :=
  ⟨high_of_embed T t k, embed_high T t k⟩

end Cost.AlternatingS
