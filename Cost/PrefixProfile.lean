import Cost.PrefixCascade
import Cost.PrefixPublic
import Index.Sharp.Control

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

namespace Profile

abbrev Mask (r : Nat) := Fin r → Bool
def masks (r : Nat) : Listing (Mask r) := .arr r .bool

instance {r : Nat} : DecidableEq (Mask r) := Listing.decFunc (.fin r)

def zero (r : Nat) : Mask r := fun _ => false
def union {r : Nat} (a b : Mask r) : Mask r := fun i => a i || b i

theorem union_assoc {r : Nat} (a b c : Mask r) : union (union a b) c = union a (union b c) := by
  funext i
  exact Bool.or_assoc _ _ _

@[simp] theorem zero_union {r : Nat} (a : Mask r) : union (zero r) a = a := by
  funext i
  rfl

@[simp] theorem union_zero {r : Nat} (a : Mask r) : union a (zero r) = a := by
  funext i
  simp [union,zero]

structure Rel (n r : Nat) where
  has : Fin n → Mask r → Fin n → Bool

def relations (n r : Nat) : Listing (Rel n r) :=
  ⟨(Listing.arr n ((masks r).func (.arr n .bool))).elems.map Rel.mk,
    fun x => List.mem_map.mpr ⟨x.has,Listing.covers _ _,rfl⟩⟩

instance {n r : Nat} : DecidableEq (Rel n r) := by
  letI : DecidableEq (Fin n → Bool) := Listing.decFunc (.fin n)
  letI : DecidableEq (Mask r → Fin n → Bool) := Listing.decFunc (masks r)
  letI : DecidableEq (Fin n → Mask r → Fin n → Bool) := Listing.decFunc (.fin n)
  rintro ⟨a⟩ ⟨b⟩
  exact decidable_of_iff (a = b) (by rw [Rel.mk.injEq])

variable {n r : Nat}

theorem rel_ext {a b : Rel n r} (h : ∀ i m j, a.has i m j ↔ b.has i m j) : a = b := by
  have eq : a.has = b.has := by
    funext i m j
    exact Bool.eq_iff_iff.mpr (h i m j)
  cases a; cases b; cases eq; rfl

private def test {X : Type} (xs : Listing X) (p : X → Bool) := xs.elems.any p

@[simp] private theorem test_iff {X : Type} (xs : Listing X) (p : X → Bool) :
    test xs p = true ↔ ∃ x, p x = true := by
  rw [test,List.any_eq_true]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,xs.covers x,h⟩⟩

def mul (a b : Rel n r) : Rel n r :=
  ⟨fun i m j => test (.fin n) fun p => test (masks r) fun x => test (masks r) fun y =>
    a.has i x p && b.has p y j && decide (m = union x y)⟩

theorem mul_iff {a b : Rel n r} {i j : Fin n} {m : Mask r} :
    (mul a b).has i m j ↔ ∃ p x y, a.has i x p ∧ b.has p y j ∧ m = union x y := by
  simp [mul,and_assoc]

theorem mul_assoc (a b c : Rel n r) : mul (mul a b) c = mul a (mul b c) := by
  apply rel_ext
  intro i v j
  simp only [mul_iff]
  constructor
  · rintro ⟨r,_,z,⟨p,x,y,h,g,rfl⟩,f,rfl⟩
    exact ⟨p,x,_,h,⟨r,y,z,g,f,rfl⟩,union_assoc ..⟩
  · rintro ⟨p,x,_,h,⟨r,y,z,g,f,rfl⟩,rfl⟩
    exact ⟨r,_,z,⟨p,x,y,h,g,rfl⟩,f,(union_assoc ..).symm⟩

def one (n r : Nat) : Rel n r := ⟨fun i m j => decide (i = j ∧ m = zero r)⟩

theorem one_iff {i j : Fin n} {m : Mask r} : (one n r).has i m j ↔ i = j ∧ m = zero r := by
  simp [one]

theorem one_mul (a : Rel n r) : mul (one n r) a = a := by
  apply rel_ext
  intro i v j
  simp [mul_iff,one_iff,and_assoc]

theorem mul_one (a : Rel n r) : mul a (one n r) = a := by
  apply rel_ext
  intro i v j
  simp only [mul_iff,one_iff]
  constructor
  · rintro ⟨p,x,y,h,⟨rfl,rfl⟩,rfl⟩
    simpa
  · intro h
    exact ⟨j,v,zero r,h,⟨rfl,rfl⟩,by simp⟩

abbrev algebra (n r : Nat) : Sharp.Alg (Rel n r) where
  M := Rel n r
  eq := inferInstance
  elts := relations n r
  one := one n r
  mul := mul
  sharp := id
  letter := id
  signal := fun _ _ => false
  assoc := mul_assoc
  left := one_mul
  right := mul_one
  sh_left := fun _ h => h
  sh_right := fun _ h => h
  sh_idem := fun _ h => h

end Profile

variable {l r : Nat} {A : Aut l} {V : Type} {visible : Fin l → V} {t : InputTree l}
variable {δ η : Word.Ray} {hit : Fin r → Fin l → Prop}
open Profile

/-- An edge relation obtained by choosing the private letter, its whole
transition and the full accepting completion in the other child. -/
noncomputable def edgeRelation (A : Aut l) (visible : Fin l → V) (t : InputTree l)
    (hit : Fin r → Fin l → Prop) (δ : Word.Ray) (i : Nat) : Rel A.states r := by
  classical
  exact ⟨fun a mask b => decide (∃ e : EdgeChoice A visible t δ i a b, ∀ j,
    mask j = true ↔ e.scores (hit j))⟩

theorem edgeRelation_iff {a b : A.Q} {i : Nat} {m : Mask r} :
    (edgeRelation A visible t hit δ i).has a m b ↔
      ∃ e : EdgeChoice A visible t δ i a b, ∀ j, m j = true ↔ e.scores (hit j) := by
  simp [edgeRelation]

theorem edgeRelation_same {i : Nat} (addr : pref δ i = pref η i) (dir : δ i = η i) :
    edgeRelation A visible t hit δ i = edgeRelation A visible t hit η i := by
  have transfer {δ η : Word.Ray} (addr : pref δ i = pref η i) (dir : δ i = η i)
      (a b : A.Q) (m : Mask r) :
      (edgeRelation A visible t hit δ i).has a m b → (edgeRelation A visible t hit η i).has a m b := by
    rintro h
    obtain ⟨e,exactScores⟩ := edgeRelation_iff.mp h
    refine edgeRelation_iff.mpr ⟨e.same_ray addr dir,fun j => ?_⟩
    simpa only [EdgeChoice.scores,EdgeChoice.same_ray,sideRoot,addr,dir] using exactScores j
  apply rel_ext
  intro a m b
  exact ⟨transfer addr dir a b m,transfer addr.symm dir.symm a b m⟩

def PathMask (A : Aut l) (visible : Fin l → V) (t : InputTree l)
    (hit : Fin r → Fin l → Prop) (δ : Word.Ray) (u v : Nat) (a b : A.Q) (m : Mask r) :=
  ∃ path : PathChoice A visible t δ u v a b, ∀ j, m j = true ↔ ∃ i, path.scoreAt (hit j) i

theorem mask_one {u : Nat} {a b : A.Q} {m : Mask r} :
    PathMask A visible t hit δ u u a b m ↔ (one A.states r).has a m b := by
  rw [one_iff]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p.start.symm.trans p.finish,?_⟩
    funext j
    cases v : m j
    · exact rfl
    · obtain ⟨i,lo,hi,_⟩ := (h j).mp v
      omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨fun _ => a,rfl,rfl,fun _ lo hi => (by omega : False).elim⟩,fun j => ?_⟩
    constructor
    · simp [zero]
    · rintro ⟨i,lo,hi,_⟩
      omega

theorem mask_edge {u : Nat} {a b : A.Q} {m : Mask r} :
    PathMask A visible t hit δ u (u+1) a b m ↔ (edgeRelation A visible t hit δ u).has a m b := by
  rw [edgeRelation_iff]
  constructor
  · rintro ⟨p,mask⟩
    let e := p.edge u (Nat.le_refl _) (Nat.lt_succ_self _)
    let e' : EdgeChoice A visible t δ u a b := castEdge e p.start p.finish
    refine ⟨e',fun j => ?_⟩
    have same := castEdge_scores e p.start p.finish (hit j)
    rw [show e'.scores (hit j) = e.scores (hit j) from same,mask j]
    constructor
    · rintro ⟨i,lo,hi,h⟩
      have eq : i = u := by omega
      subst i
      exact h
    · exact fun h => ⟨u,Nat.le_refl _,Nat.lt_succ_self _,h⟩
  · rintro ⟨edge,mask⟩
    let q i := if i = u then a else b
    have atU : q u = a := by simp [q]
    have atV : q (u+1) = b := by simp [q]
    let step (i : Nat) (lo : u ≤ i) (hi : i < u+1) :
        EdgeChoice A visible t δ i (q i) (q (i+1)) :=
      (show u = i by omega) ▸ (atU.symm ▸ atV.symm ▸ edge : EdgeChoice A visible t δ u (q u) (q (u+1)))
    refine ⟨⟨q,atU,atV,step⟩,fun j => ?_⟩
    rw [mask j]
    have exactScore : (step u (Nat.le_refl _) (Nat.lt_succ_self _)).scores (hit j) =
        edge.scores (hit j) := transport_scores edge atU.symm atV.symm _
    constructor
    · intro h
      exact ⟨u,Nat.le_refl _,Nat.lt_succ_self _,exactScore.mpr h⟩
    · rintro ⟨i,lo,hi,h⟩
      have eq : i = u := by omega
      subst i
      exact exactScore.mp h

theorem mask_concat {u v w : Nat} {a b : A.Q} {m : Mask r} (uv : u ≤ v) (vw : v ≤ w) :
    PathMask A visible t hit δ u w a b m ↔
      ∃ q x y, PathMask A visible t hit δ u v a q x ∧
        PathMask A visible t hit δ v w q b y ∧ m = union x y := by
  classical
  constructor
  · rintro ⟨all,score⟩
    let left : PathChoice A visible t δ u v a (all.state v) :=
      ⟨all.state,all.start,rfl,fun i lo hi => all.edge i lo (by omega)⟩
    let right : PathChoice A visible t δ v w (all.state v) b :=
      ⟨all.state,rfl,all.finish,fun i lo hi => all.edge i (by omega) hi⟩
    let x j := decide (∃ i, left.scoreAt (hit j) i)
    let y j := decide (∃ i, right.scoreAt (hit j) i)
    refine ⟨all.state v,x,y,⟨left,fun j => Iff.of_eq decide_eq_true_eq⟩,
      ⟨right,fun j => Iff.of_eq decide_eq_true_eq⟩,?_⟩
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [union,Bool.or_eq_true,x,y,decide_eq_true_eq,score j]
    constructor
    · rintro ⟨i,lo,hi,h⟩
      by_cases lt : i < v
      · exact .inl ⟨i,lo,lt,h⟩
      · exact .inr ⟨i,by omega,hi,h⟩
    · rintro (⟨i,lo,hi,h⟩ | ⟨i,lo,hi,h⟩)
      · exact ⟨i,lo,by omega,h⟩
      · exact ⟨i,by omega,hi,h⟩
  · rintro ⟨q,x,y,⟨left,hl⟩,⟨right,hr⟩,rfl⟩
    obtain ⟨p,keepLeft,keepRight,impliesSide⟩ := left.append right uv vw
    refine ⟨p,fun j => ?_⟩
    simp only [union,Bool.or_eq_true,hl j,hr j]
    constructor
    · rintro (⟨i,h⟩ | ⟨i,h⟩)
      · exact ⟨i,keepLeft _ _ h⟩
      · exact ⟨i,keepRight _ _ h⟩
    · rintro ⟨i,h⟩
      rcases impliesSide _ _ h with lhs | rhs
      · exact .inl ⟨i,lhs⟩
      · exact .inr ⟨i,rhs⟩

theorem product_exact {u v : Nat} (uv : u ≤ v) {a b : A.Q} {m : Mask r} :
    (Cascade.product (algebra A.states r) (edgeRelation A visible t hit δ) u v).has a m b ↔
      PathMask A visible t hit δ u v a b m := by
  induction v generalizing b m with
  | zero =>
    have eq : u = 0 := by omega
    subst u
    rw [Cascade.product_empty]
    exact mask_one.symm
  | succ v ih =>
    by_cases eq : u = v+1
    · subst u
      rw [Cascade.product_empty]
      exact mask_one.symm
    · have le : u ≤ v := by omega
      rw [← Cascade.product_add _ _ le (show v ≤ v+1 from Nat.le_succ v), Cascade.product_one]
      change (mul _ _).has _ _ _ ↔ _
      rw [mul_iff,mask_concat le (show v ≤ v+1 from Nat.le_succ v)]
      simp only [ih le,mask_edge.symm]

theorem loop_product {u v : Nat} (uv : u ≤ v) (q : A.Q) (i : Fin r) :
    Loop visible t δ u v q (hit i) ↔
      ∃ m : Mask r, (Cascade.product (algebra A.states r) (edgeRelation A visible t hit δ) u v).has q m q ∧ m i = true := by
  classical
  constructor
  · rintro ⟨p,j,h⟩
    let m j := decide (∃ k, p.scoreAt (hit j) k)
    exact ⟨m, (product_exact uv).mpr ⟨p,fun _ => Iff.of_eq decide_eq_true_eq⟩, (Iff.of_eq decide_eq_true_eq).mpr ⟨j,h⟩⟩
  · rintro ⟨m,rep,present⟩
    obtain ⟨p,exactScores⟩ := (product_exact uv).mp rep
    obtain ⟨j,h⟩ := (exactScores i).mp present
    exact ⟨p,j,h⟩

/-- The profile-cascade colors on cut addresses. Every ray reaching
an address computes the same color there. -/
noncomputable def returnColor (A : Aut l) (visible : Fin l → V) (t : InputTree l)
    (hit : Fin r → Fin l → Prop) (u : Addr) :
    Option (Fin (Cascade.size (algebra A.states r) * Cascade.size (algebra A.states r))) :=
  Cascade.color (algebra A.states r) (edgeRelation A visible t hit (fun j => u[j]!)) u.length

theorem returnColor_along (δ : Word.Ray) (n : Nat) :
    returnColor A visible t hit (pref δ n) =
      Cascade.color (algebra A.states r) (edgeRelation A visible t hit δ) n := by
  let η (i : Nat) := (pref δ n)[i]!
  have same : pref η n = pref δ n := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    change (pref δ n)[i]! = δ i
    rw [getElem!_pos (pref δ n) i hj]
    simp
  unfold returnColor
  rw [show (pref δ n).length = n by simp]
  exact Cascade.color_congr _ (fun i lo => edgeRelation_same
    (pref_agree_down same (Nat.le_of_lt lo)) (ray_agree_down same lo))

/-- The concrete return interface satisfies the hypotheses of both
interval estimates and the semantic last-block comparison. -/
noncomputable def profileReturns (A : Aut l) (visible : Fin l → V) (t : InputTree l)
    (hit : Fin r → Fin l → Prop) :
    TreeReturns A visible t (Cascade.size (algebra A.states r) * Cascade.size (algebra A.states r)) hit where
  color := returnColor A visible t hit
  present := fun u pos => by
    have hp : 0 < u.length := List.length_pos_iff.mpr pos
    exact ⟨_,Cascade.color_pos _ hp⟩
  absorbs := fun i δ => by
    have same : (fun j => returnColor A visible t hit (pref δ j)) =
        Cascade.color (algebra A.states r) (edgeRelation A visible t hit δ) :=
      funext (returnColor_along δ)
    rw [same]
    intro c u v w ret vw group q
    have eq := Cascade.product_absorb _ ret.1 vw ret.2.1 group
    rw [loop_product (Nat.le_of_lt ret.1),loop_product (by have := ret.1; omega),eq]

end Cost.Prefix
