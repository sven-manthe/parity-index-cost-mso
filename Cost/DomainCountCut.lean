import Cost.DomainSingleton
/-! The finite-prefix closure of a finite union of generated singletons.
At a cut the current state of the other automaton is checked against the
language of the chosen generator state. -/
namespace Index.Domain
open Factor Round
open Cost.Prefix.Deactivate (Generator)
open Cost.Reg (union union_iff)
variable {l : Nat}

/-- At most countable, including the empty language. A covering
sequence may skip places or contain trees outside the language. -/
def CountableLanguage (P : Aut l) :=
  ∃ e : Nat → Option (InputTree l), ∀ t, P.accepts t → ∃ k, e k = some t

namespace Count

def below {α : Type} (t : Addr → α) (u : Addr) : Addr → α := fun v => t (u++v)

@[simp] theorem below_nil {α : Type} (t : Addr → α) : below t [] = t := rfl
@[simp] theorem below_append {α : Type} (t : Addr → α) (u v : Addr) :
    below t (u++v) = below (below t u) v := by funext w; simp [below]

theorem root_iff (P : Aut l) (t : InputTree l) :
    P.accepts t ↔ ∃ q, P.initial q ∧ (fromState P q).accepts t := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨_,h.1.1,_,subtree P h []⟩
  · rintro ⟨q,i,ρ,h⟩
    exact ⟨ρ,⟨by rw [root_state P h]; exact i,h.1.2⟩,h.2⟩

theorem node_iff (P : Aut l) (q : P.Q) (t : InputTree l) :
    (fromState P q).accepts t ↔ ∃ x y, P.delta (t []) q x y ∧
    (fromState P x).accepts (below t [false]) ∧ (fromState P y).accepts (below t [true]) := by
  constructor
  · rintro ⟨ρ,h⟩
    refine ⟨ρ [false],ρ [true],?_,⟨_,subtree _ h [false]⟩,⟨_,subtree _ h [true]⟩⟩
    rw [← root_state P h]
    exact h.1.2 []
  · rintro ⟨x,y,k,h,g⟩
    have eq : graft (t []) (below t [false]) (below t [true]) = t := by
      funext u; rcases u with _|⟨_|_,_⟩ <;> rfl
    exact eq ▸ graft_accepts P k h g

theorem bad_branch {M : Addr → Prop} (root : M []) (child : ∀ u, M u → ∃ d, M (u++[d])) :
    ∃ d : Word.Ray, ∀ i, M (Odd.pref d i) := by
  let A := {a // M a}
  let bit (a : A) := Classical.choose (child a.val a.property)
  let step (a : A) : A := ⟨_,Classical.choose_spec (child a.val a.property)⟩
  let seq := Nat.rec (motive := fun _ => A) ⟨[],root⟩ (fun _ x => step x)
  let d (i : Nat) := bit (seq i)
  have eq (i) : Odd.pref d i = (seq i).val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Odd.pref_succ,ih]
  exact ⟨d,fun i => by rw [eq]; exact (seq i).property⟩

namespace Cut

variable (E : Aut l)

inductive Closure : InputTree l → Prop
  | leaf {t} (h : E.accepts t) : Closure t
  | node {t} (left : Closure (below t [false])) (right : Closure (below t [true])) : Closure t

theorem closure_of_ray (t : InputTree l)
    (h : ∀ d : Word.Ray, ∃ i, E.accepts (below t (Odd.pref d i))) : Closure E t := by
  apply Classical.byContradiction
  intro no
  obtain ⟨d,h'⟩ := bad_branch (M := fun u => ¬ Closure E (below t u)) no (by
    intro u bad
    by_cases k : Closure E (below t (u++[false]))
    · refine ⟨true,fun r => bad (.node ?_ ?_)⟩ <;> rwa [← below_append]
    exact ⟨false,k⟩)
  obtain ⟨i,hit⟩ := h d
  exact h' i (.leaf hit)

private def bank (xs : List (InputTree l)) : Nat → List (InputTree l)
  | 0 => xs
  | n+1 =>
    let ys := bank xs n
    ys ++ (List.finRange l).flatMap fun a => ys.flatMap fun s => ys.map fun t => graft a s t

theorem countable (D : Aut l) (fin : FiniteLanguage E) (cover : ∀ t, D.accepts t → Closure E t) :
    CountableLanguage D := by
  obtain ⟨xs,h⟩ := fin
  have mono {s : InputTree l} {i j : Nat} (le : i ≤ j) (mem : s ∈ bank xs i) : s ∈ bank xs j := by
    induction le with
    | refl => exact mem
    | step _ ih => rw [bank]; exact List.mem_append_left _ ih
  have inBank {s : InputTree l} (ok : Closure E s) : ∃ n, s ∈ bank xs n := by
    induction ok with
    | leaf a => exact ⟨0,h _ a⟩
    | @node t _ _ ih jh =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,hj⟩ := jh
      refine ⟨max i j + 1,?_⟩
      rw [bank]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t [],List.mem_finRange _,
        List.mem_flatMap.mpr ⟨_,mono (Nat.le_max_left i j) hi,
          List.mem_map.mpr ⟨_,mono (Nat.le_max_right i j) hj,?_⟩⟩⟩)
      funext u; rcases u with _|⟨_|_,_⟩ <;> rfl
  classical
  let enum (k : Nat) := if h : ∃ p : Nat × Nat, Pilot.pair p.1 p.2 = k then
      (bank xs (Classical.choose h).1)[(Classical.choose h).2]? else none
  refine ⟨enum,fun t a => ?_⟩
  obtain ⟨n,hn⟩ := inBank (cover t a)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hn
  refine ⟨Pilot.pair n i,?_⟩
  have ex : ∃ p : Nat × Nat, Pilot.pair p.1 p.2 = Pilot.pair n i := ⟨(n,i),rfl⟩
  have ⟨e,f⟩ := Pilot.pair_eq.mp (Classical.choose_spec ex)
  simp only [enum,dite_eq_left ex,e,f,hi]

/-- A finite collection of singleton tests with priority zero. -/
structure Stock (l : Nat) where
  aut : Aut l
  zero : ∀ q, aut.priority q = 0
  finite : FiniteLanguage aut
  unique : ∀ q, aut.initial q → ∀ t s, (fromState aut q).accepts t →
    (fromState aut q).accepts s → t = s

def single {n : Nat} (G : Generator l n) : Stock l where
  aut := G.aut
  zero _ := rfl
  finite := ⟨[G.tree],fun t h => List.mem_singleton.mpr ((G.singleton t).mp h)⟩
  unique _ h t s a b := ((G.singleton t).mp ((root_iff _ _).mpr ⟨_,h,a⟩)).trans
    ((G.singleton s).mp ((root_iff _ _).mpr ⟨_,h,b⟩)).symm

def noneStock (l : Nat) : Stock l where
  aut := empty l
  zero q := Fin.elim0 q
  finite := ⟨[],fun t h => (empty_iff t h).elim⟩
  unique q := Fin.elim0 q

def combine (A B : Stock l) : Stock l where
  aut := union A.aut B.aut
  zero q := by
    simp only [union]
    cases (Cost.Reg.sum A.aut B.aut).read q with
    | inl x => exact A.zero x
    | inr x => exact B.zero x
  finite := by
    obtain ⟨xs,a⟩ := A.finite
    obtain ⟨ys,b⟩ := B.finite
    exact ⟨xs++ys,fun t h => List.mem_append.mpr (((union_iff ..).mp h).imp (a t) (b t))⟩
  unique := by
    intro q h t s a b
    let P := A.aut
    let R := B.aut
    let L := Cost.Reg.sum P R
    have side (w) (m : (fromState (union P R) q).accepts w) :
        (∀ x, L.read q = .inl x → (fromState P x).accepts w) ∧
        (∀ x, L.read q = .inr x → (fromState R x).accepts w) := by
      obtain ⟨ρ,k⟩ := m
      have start : ρ [] = q := root_state _ k
      let r (u : Addr) := L.read (ρ u)
      have step : ∀ u, Cost.Reg.rule P R (w u) (r u) (r (u++[false])) (r (u++[true])) :=
        k.1.2
      constructor
      · intro x ex
        have one (u) : ∃ z, r u = .inl z := by
          induction u using Labeling.snocInd with
          | nil => exact ⟨x,by rw [show r [] = L.read q from congrArg L.read start,ex]⟩
          | snoc u d ih =>
            obtain ⟨z,e⟩ := ih
            have leg := step u
            cases i : r (u++[false]) <;> cases j : r (u++[true]) <;> cases d <;>
              simp [i,j,e,Cost.Reg.rule] at leg ⊢
        obtain ⟨f,eq⟩ := Classical.axiomOfChoice one
        have init : f [] = x := Sum.inl.inj ((eq []).symm.trans ((congrArg L.read start).trans ex))
        simp only [eq,Cost.Reg.rule] at step
        exact ⟨f,⟨decide_eq_true init,step⟩,fun _ => ⟨0,rfl,
          fun n => ⟨n,Nat.le_refl _,A.zero _⟩,0,fun _ _ => Nat.le_of_eq (A.zero _)⟩⟩
      · intro x ex
        have one (u) : ∃ z, r u = .inr z := by
          induction u using Labeling.snocInd with
          | nil => exact ⟨x,by rw [show r [] = L.read q from congrArg L.read start,ex]⟩
          | snoc u d ih =>
            obtain ⟨z,e⟩ := ih
            have leg := step u
            cases i : r (u++[false]) <;> cases j : r (u++[true]) <;> cases d <;>
              simp [i,j,e,Cost.Reg.rule] at leg ⊢
        obtain ⟨f,eq⟩ := Classical.axiomOfChoice one
        have init : f [] = x := Sum.inr.inj ((eq []).symm.trans ((congrArg L.read start).trans ex))
        simp only [eq,Cost.Reg.rule] at step
        exact ⟨f,⟨decide_eq_true init,step⟩,fun _ => ⟨0,rfl,
          fun n => ⟨n,Nat.le_refl _,B.zero _⟩,0,fun _ _ => Nat.le_of_eq (B.zero _)⟩⟩
    change Cost.Reg.good P R (L.read q) at h
    cases e : L.read q with
    | inl x => rw [e] at h; exact A.unique _ h _ _ ((side t a).1 _ e) ((side s b).1 _ e)
    | inr x => rw [e] at h; exact B.unique _ h _ _ ((side t a).2 _ e) ((side s b).2 _ e)

def collect : List (Stock l) → Stock l
  | [] => noneStock l
  | S::Ss => combine S (collect Ss)

theorem collect_mem {S : Stock l} {xs : List (Stock l)} (h : S ∈ xs) {t : InputTree l}
    (a : S.aut.accepts t) : (collect xs).aut.accepts t := by
  induction xs with
  | nil => cases h
  | cons T Ts ih =>
    rw [collect]
    apply (union_iff ..).mpr
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl a
    · exact .inr (ih e)

variable (B : Aut l)

def permitted (q : B.Q) (e : E.Q) :=
  E.initial e && subsetTest guidableComplement Limit.trees.adapt (fromState E e) (fromState B q)

theorem permitted_iff (q : B.Q) (e : E.Q) :
    permitted E B q e ↔ E.initial e ∧
      ∀ t, (fromState E e).accepts t → (fromState B q).accepts t := by
  rw [permitted,Bool.and_eq_true,subset_iff]

def rule (a : Fin l) : B.Q ⊕ E.Q → B.Q ⊕ E.Q → B.Q ⊕ E.Q → Bool
  | .inl q,.inl x,.inl y => B.delta a q x y
  | .inl q,.inr x,.inr y =>
    (List.finRange E.states).any fun e => permitted E B q e && E.delta a e x y
  | .inr e,.inr x,.inr y => E.delta a e x y
  | _,_,_ => false

def compile : Aut l where
  states := (Cost.Reg.sum B E).elems.length
  initial q := ((Cost.Reg.sum B E).read q).elim B.initial (fun _ => false)
  priority q := ((Cost.Reg.sum B E).read q).elim (fun _ => 1) (fun _ => 0)
  delta a q x y := rule E B a ((Cost.Reg.sum B E).read q) ((Cost.Reg.sum B E).read x)
    ((Cost.Reg.sum B E).read y)

theorem inside : (compile E B).inside 0 1 := by
  intro q
  simp only [compile]
  cases (Cost.Reg.sum B E).read q <;> simp [Sum.elim]

private theorem fixed {t : InputTree l} {e : E.Q} (a : (fromState E e).accepts t) :
    (fromState (compile E B) ((Cost.Reg.sum B E).code (.inr e))).accepts t := by
  obtain ⟨ρ,h⟩ := a
  refine ⟨fun u => (Cost.Reg.sum B E).code (.inr (ρ u)),⟨?_,?_⟩,?_⟩
  · simp [fromState,root_state E h]; rfl
  · simp only [fromState,compile,Listing.read_code,rule]
    exact h.1.2
  · simp only [fromState,compile,Listing.read_code,Sum.elim]
    exact fun _ => ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩

private theorem complete (S : Stock l) {t : InputTree l} {q : B.Q}
    (a : (fromState B q).accepts t) (cut : Closure S.aut t) :
    (fromState (compile S.aut B) ((Cost.Reg.sum B S.aut).code (.inl q))).accepts t := by
  induction cut generalizing q with
  | @leaf t leaf =>
    obtain ⟨e,init,acc⟩ := (root_iff _ _).mp leaf
    have allow := (permitted_iff _ B q e).mpr ⟨init,fun u h => (S.unique e init _ _ acc h) ▸ a⟩
    obtain ⟨x,y,k,h,g⟩ := (node_iff _ _ _).mp acc
    refine (node_iff ..).mpr ⟨_,_,?_,fixed _ B h,fixed _ B g⟩
    simp only [compile,Listing.read_code,rule]
    exact List.any_eq_true.mpr ⟨e,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨allow,k⟩⟩
  | node _ _ left right =>
    obtain ⟨x,y,k,h,g⟩ := (node_iff _ _ _).mp a
    refine (node_iff ..).mpr ⟨_,_,?_,left h,right g⟩
    simp only [compile,Listing.read_code,rule]
    exact k

private theorem sound (zero : ∀ q, E.priority q = 0) {t : InputTree l}
    (a : (compile E B).accepts t) : B.accepts t ∧ Closure E t := by
  obtain ⟨ρ,⟨init,step⟩,fair⟩ := a
  let r (u : Addr) := (Cost.Reg.sum B E).read (ρ u)
  change (r []).elim B.initial (fun _ => false) at init
  change ∀ u, rule E B (t u) (r u) (r (u++[false])) (r (u++[true])) at step
  change ∀ d : Word.Ray, MaxEven (fun i => (r (Odd.pref d i)).elim (fun _ => 1) (fun _ => 0)) at fair
  have side {u e} (start : r u = .inr e) : (fromState E e).accepts (below t u) := by
    have ex (v : Addr) : ∃ z, r (u++v) = .inr z := by
      induction v using Labeling.snocInd with
      | nil => exact ⟨_,by simpa using start⟩
      | snoc v d ih =>
        obtain ⟨z,h⟩ := ih
        have k := step (u++v)
        rw [h] at k
        rw [← List.append_assoc]
        cases x : r (u++v++[false]) <;> cases y : r (u++v++[true]) <;> cases d <;>
          simp [rule,x,y,-List.append_assoc] at k ⊢
    obtain ⟨f,eq⟩ := Classical.axiomOfChoice ex
    have first : f [] = e := Sum.inr.inj ((eq []).symm.trans (by simpa using start))
    refine ⟨f,⟨decide_eq_true first,?_⟩,fun _ => ⟨0,rfl,fun n => ⟨n,Nat.le_refl _,zero _⟩,
      0,fun _ _ => Nat.le_of_eq (zero _)⟩⟩
    intro v
    have k := step (u++v)
    rw [List.append_assoc,List.append_assoc,eq,eq,eq] at k
    exact k
  let bad (u) := ∃ q, r u = .inl q ∧
      ¬ ((fromState B q).accepts (below t u) ∧ Closure E (below t u))
  have child (u) (h : bad u) : ∃ d, bad (u++[d]) := by
    obtain ⟨q,hq,no⟩ := h
    have k := step u
    rw [hq] at k
    cases x : r (u++[false]) <;> cases y : r (u++[true]) <;> rw [x,y] at k
    · rename_i i j
      apply Classical.byContradiction
      intro impossible
      have ⟨a,c⟩ := Classical.byContradiction fun m => impossible ⟨false,i,x,m⟩
      have ⟨b,d⟩ := Classical.byContradiction fun m => impossible ⟨true,j,y,m⟩
      rw [below_append] at a b c d
      exact no ⟨(node_iff ..).mpr ⟨i,j,by simpa [below,rule] using k,a,b⟩,.node c d⟩
    · cases k
    · cases k
    · obtain ⟨e,_,m⟩ := List.any_eq_true.mp k
      obtain ⟨permit,leg⟩ := Bool.and_eq_true_iff.mp m
      obtain ⟨first,sub⟩ := (permitted_iff ..).mp permit
      have ok : (fromState E e).accepts (below t u) := (node_iff ..).mpr
        ⟨_,_,by simp only [below,List.append_nil]; exact leg,by rw [← below_append]; exact side x,by rw [← below_append]; exact side y⟩
      exact (no ⟨sub _ ok,.leaf ((root_iff ..).mpr ⟨_,first,ok⟩)⟩).elim
  cases start : r [] with
  | inr e => rw [start] at init; cases init
  | inl q =>
    rw [start] at init
    suffices good : (fromState B q).accepts t ∧ Closure E t from
      ⟨(root_iff ..).mpr ⟨_,init,good.1⟩,good.2⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨d,h⟩ := bad_branch (M := bad) ⟨_,start,no⟩ child
    obtain ⟨e,par,often,_⟩ := fair d
    obtain ⟨i,_,hit⟩ := often 0
    obtain ⟨z,eq,_⟩ := h i
    simp only [eq] at hit
    change 1 = e at hit
    omega

theorem compile_iff (S : Stock l) (t : InputTree l) :
    (compile S.aut B).accepts t ↔ B.accepts t ∧ Closure S.aut t := by
  refine ⟨sound _ B S.zero,?_⟩
  rintro ⟨a,c⟩
  obtain ⟨q,h,k⟩ := (root_iff ..).mp a
  refine (root_iff ..).mpr ⟨_,?_,complete B S k c⟩
  simp only [compile,Listing.read_code,Sum.elim]
  exact h

theorem every (S : Stock l) (cover : ∀ t, B.accepts t → Closure S.aut t) : Every B 0 1 := by
  intro A sub
  exact ⟨compile S.aut A,inside _ _,fun t =>
    (compile_iff A S t).trans (and_iff_left_of_imp (fun a => cover _ (sub t a)))⟩

end Cut
end Count
end Index.Domain
