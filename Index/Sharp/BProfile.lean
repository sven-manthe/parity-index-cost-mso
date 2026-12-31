import Index.Sharp.Control
import Index.Sharp.Spec

/-! Finite labelled relations. Labels take pointwise maxima. -/
namespace Index.Sharp.B

variable {l : Nat} (T : WordTable l)
abbrev Q := Fin T.states
abbrev C := Fin T.counters

private def palette : List Nat :=
  0 :: (((Listing.fin T.states).prod ((Listing.fin l).prod (.fin T.states))).elems.map
    (fun z => T.priority z.1 z.2.1 z.2.2))

def top := (palette T).max (by simp [palette])

theorem pri_le (a b : Q T) (x : Fin l) : T.priority a x b ≤ top T := by
  apply List.le_max_of_mem (l := palette T)
  exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(a,x,b),Listing.covers _ _,rfl⟩))

structure Lab where
  d : Fin (top T + 1)
  op : C T → Fin 3

def labs : Listing (Lab T) :=
  ⟨((Listing.fin (top T + 1)).prod (.arr _ (.fin 3))).elems.map
    (fun z => ⟨z.1,z.2⟩), fun x => List.mem_map.mpr ⟨(x.d,x.op),Listing.covers _ _,rfl⟩⟩

instance : DecidableEq (Lab T) := by
  letI : DecidableEq (C T → Fin 3) := Listing.decFunc (.fin _)
  rintro ⟨d,a⟩ ⟨e,b⟩
  exact decidable_of_iff (d = e ∧ a = b) (by rw [Lab.mk.injEq])

def test (X : Type) (xs : Listing X) (p : X → Bool) := xs.elems.any p

@[simp] theorem test_iff {X : Type} (xs : Listing X) (p : X → Bool) :
    test X xs p = true ↔ ∃ x, p x = true := by
  rw [test,List.any_eq_true]
  exact ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩, fun ⟨x,h⟩ => ⟨x,xs.covers x,h⟩⟩

structure Mat where
  has : Q T → Lab T → Q T → Bool

def mats : Listing (Mat T) :=
  ⟨(Listing.arr _ ((labs T).func (.arr _ .bool))).elems.map Mat.mk,
   fun x => List.mem_map.mpr ⟨x.has,Listing.covers _ _,rfl⟩⟩

instance : DecidableEq (Mat T) := by
  letI : DecidableEq (Q T → Bool) := Listing.decFunc (.fin _)
  letI : DecidableEq (Lab T → Q T → Bool) := Listing.decFunc (labs T)
  letI : DecidableEq (Q T → Lab T → Q T → Bool) := Listing.decFunc (.fin _)
  rintro ⟨a⟩ ⟨b⟩
  exact decidable_of_iff (a = b) (by rw [Mat.mk.injEq])

variable {T}

theorem mat_ext {a b : Mat T} (h : ∀ i v j, a.has i v j ↔ b.has i v j) : a = b := by
  have eq : a.has = b.has := by
    funext i v j; exact Bool.eq_iff_iff.mpr (h i v j)
  cases a; cases b; cases eq; rfl

theorem lab_ext {a b : Lab T} (h : a.d.val = b.d.val)
    (g : ∀ i, (a.op i).val = (b.op i).val) : a = b := by
  have e := Fin.ext h
  have f : a.op = b.op := funext (fun i => Fin.ext (g i))
  cases a; cases b; cases e; cases f; rfl

def mx {n : Nat} (a b : Fin n) : Fin n := ⟨max a.val b.val,by omega⟩

def add (a b : Lab T) : Lab T := ⟨mx a.d b.d,fun i => mx (a.op i) (b.op i)⟩

def zero (T : WordTable l) : Lab T := ⟨⟨0,Nat.zero_lt_succ _⟩,fun _ => 0⟩

theorem add_assoc (a b c : Lab T) : add (add a b) c = add a (add b c) := by
  apply lab_ext <;> simp [add,mx,Nat.max_assoc]

@[simp] theorem add_self (a : Lab T) : add a a = a := by
  apply lab_ext <;> simp [add,mx]
@[simp] theorem add_zero (a : Lab T) : add a (zero T) = a := by
  apply lab_ext <;> simp [add,mx,zero]
@[simp] theorem zero_add (a : Lab T) : add (zero T) a = a := by
  apply lab_ext <;> simp [add,mx,zero]

def mul (a b : Mat T) : Mat T :=
  ⟨fun i v j => test _ (.fin _) fun p => test _ (labs T) fun x =>
    test _ (labs T) fun y => a.has i x p && b.has p y j && decide (v = add x y)⟩

theorem mul_iff {a b : Mat T} {i j : Q T} {v : Lab T} :
    (mul a b).has i v j ↔
    ∃ p x y, a.has i x p ∧ b.has p y j ∧ v = add x y := by
  simp [mul,and_assoc]

theorem mul_assoc (a b c : Mat T) : mul (mul a b) c = mul a (mul b c) := by
  apply mat_ext; intro i v j
  simp only [mul_iff]
  constructor
  · rintro ⟨r,_,z,⟨p,x,y,h,g,rfl⟩,f,rfl⟩
    exact ⟨p,x,_,h,⟨r,y,z,g,f,rfl⟩,add_assoc ..⟩
  · rintro ⟨p,x,_,h,⟨r,y,z,g,f,rfl⟩,rfl⟩
    exact ⟨r,_,z,⟨p,x,y,h,g,rfl⟩,f,(add_assoc ..).symm⟩

def one (T : WordTable l) : Mat T := ⟨fun i v j => decide (i = j ∧ v = zero T)⟩

theorem one_mul (a : Mat T) : mul (one T) a = a := by
  apply mat_ext; intro i v j
  simp [mul_iff,one,and_assoc]

theorem mul_one (a : Mat T) : mul a (one T) = a := by
  apply mat_ext; intro i v j
  rw [mul_iff]; simp only [one,decide_eq_true_eq]
  constructor
  · rintro ⟨_,x,_,h,⟨rfl,rfl⟩,rfl⟩; simpa
  · intro h; exact ⟨j,v,zero T,h,⟨rfl,rfl⟩,by simp⟩

def Good (v : Lab T) := ∀ c, (v.op c).val ≠ 1

instance (v : Lab T) : Decidable (Good v) :=
  decidable_of_iff ((Listing.fin T.counters).elems.all
    (fun c => decide ((v.op c).val ≠ 1)) = true)
    (by simp only [List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun h i => h i (Listing.covers _ _),fun h i _ => h i⟩)

def diag (e : Mat T) : Mat T :=
  ⟨fun i v j => decide (i = j ∧ Good v) && e.has i v j⟩

def sharp (e : Mat T) := mul (mul e (diag e)) e

theorem sharp_iff {e : Mat T} {a b : Q T} {v : Lab T} :
    (sharp e).has a v b ↔
    ∃ p x g y, e.has a x p ∧ Good g ∧ e.has p g p ∧ e.has p y b ∧ v = add (add x g) y := by
  simp only [sharp,mul_iff,diag,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,y,⟨p,x,g,h,⟨⟨rfl,hg⟩,loop⟩,rfl⟩,k,rfl⟩
    exact ⟨p,x,g,y,h,hg,loop,k,rfl⟩
  · rintro ⟨p,x,g,y,h,hg,loop,k,rfl⟩
    exact ⟨p,_,y,⟨p,x,g,h,⟨⟨rfl,hg⟩,loop⟩,rfl⟩,k,rfl⟩

theorem sharp_left (e : Mat T) (h : mul e e = e) : mul (sharp e) e = sharp e := by
  unfold sharp; rw [mul_assoc,h]
theorem sharp_right (e : Mat T) (h : mul e e = e) : mul e (sharp e) = sharp e := by
  unfold sharp; rw [← mul_assoc,← mul_assoc,h]

theorem sub {e : Mat T} (h : mul e e = e) {a b : Q T} {v : Lab T}
    (m : (sharp e).has a v b) : e.has a v b := by
  obtain ⟨p,x,g,y,hx,_,hg,hy,rfl⟩ := sharp_iff.mp m
  rw [← h]
  exact mul_iff.mpr ⟨p,_,y,h ▸ (mul_iff.mpr ⟨p,x,g,hx,hg,rfl⟩ : (mul e e).has a (add x g) p),hy,rfl⟩

theorem sharp_idem (e : Mat T) (h : mul e e = e) : mul (sharp e) (sharp e) = sharp e := by
  apply mat_ext; intro i v j
  constructor
  · intro m
    obtain ⟨q,x,y,hx,hy,rfl⟩ := mul_iff.mp m
    rw [← sharp_left e h]
    exact mul_iff.mpr ⟨q,x,y,hx,sub h hy,rfl⟩
  · intro m
    obtain ⟨p,x,g,y,hx,hg,h' ,hy,rfl⟩ := sharp_iff.mp m
    apply mul_iff.mpr
    exact ⟨p,_,_,sharp_iff.mpr ⟨p,x,g,g,hx,hg,h',h',rfl⟩,
      sharp_iff.mpr ⟨p,g,g,y,h',hg,h',hy,rfl⟩,by simp [add_assoc]; rw [← add_assoc g g,add_self]⟩

def signal (p x : Mat T) :=
  test _ (.fin _) fun i => test _ (.fin _) fun q => test _ (labs T) fun v =>
  test _ (labs T) fun g => T.initial i && p.has i v q && x.has q g q &&
    decide (Good g ∧ g.d.val % 2 = 0)

theorem signal_iff {p x : Mat T} :
    signal p x ↔ ∃ i q v g, T.initial i ∧ p.has i v q ∧ x.has q g q ∧ Good g ∧ g.d.val % 2 = 0 := by
  simp [signal,and_assoc]

def opVal : BOp → Fin 3
  | .hold => 0
  | .incrementCheck => 1
  | .clear => 2

def edge (T : WordTable l) (a : Q T) (x : Fin l) (b : Q T) : Lab T :=
  ⟨⟨T.priority a x b,Nat.lt_succ_iff.mpr (pri_le T a b x)⟩,
    fun c => opVal (T.action a x b c)⟩

def letter (T : WordTable l) (x : Fin l) : Mat T :=
  ⟨fun a v b => T.legal a x b && decide (v = edge T a x b)⟩

def alg (T : WordTable l) : Alg (Fin l) where
  M := Mat T
  eq := inferInstance
  elts := mats T
  one := one T
  mul := mul
  sharp := sharp
  letter := letter T
  signal := signal
  assoc := mul_assoc
  left := one_mul
  right := mul_one
  sh_left := sharp_left
  sh_right := sharp_right
  sh_idem := sharp_idem

end Index.Sharp.B
