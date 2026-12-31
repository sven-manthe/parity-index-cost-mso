import Std

/-! Graph bounds for a finite control with hierarchical digits, as in
Section 6. The vertices need only embed in the full product. -/
namespace Index.Limit.Graph
variable {a b C : Nat} {V : Type}

abbrev Digits (b a : Nat) := Fin b → Fin a

/-- Preserve all digits, or keep a prefix, advance or clear one
digit, and clear the whole remaining suffix. -/
def Step (x y : Digits b a) :=
  x = y ∨ ∃ i : Fin b, (∀ j, j < i → x j = y j) ∧
    ((y i).val = 0 ∨ (y i).val = (x i).val + 1) ∧ ∀ j, i < j → (y j).val = 0

def Zero (x : Digits b a) := ∀ j, (x j).val = 0

def hd (x : Digits (b+1) a) := (x 0).val
def tl (x : Digits (b+1) a) : Digits b a := fun j => x j.succ

theorem digits_ext {x y : Digits (b+1) a} (head : hd x = hd y) (tail : tl x = tl y) :
    x = y := by
  funext j
  cases j using Fin.cases with
  | zero => exact Fin.ext head
  | succ i => exact congrFun tail i

theorem zero_eq {x y : Digits b a} (zx : Zero x) (zy : Zero y) : x = y :=
  funext fun j => Fin.ext ((zx j).trans (zy j).symm)

theorem zero_tl {x : Digits (b+1) a} (z : Zero x) : Zero (tl x) := fun j => z j.succ

theorem zero_all {x : Digits (b+1) a} (h : hd x = 0) (t : Zero (tl x)) : Zero x := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact t j

theorem step_zero {x y : Digits b a} (z : Zero y) : Step x y := by
  cases b with
  | zero => exact .inl (funext fun j => Fin.elim0 j)
  | succ b => exact .inr ⟨0,fun j h => by simp at h,.inl (z 0),fun j _ => z j⟩

theorem cases_step {x y : Digits (b+1) a} (s : Step x y) :
    (hd x = hd y ∧ Step (tl x) (tl y)) ∨ Zero y ∨
      (hd y = hd x + 1 ∧ Zero (tl y)) := by
  rcases s with rfl|⟨i,prefixEq,act,suffixEq⟩
  · exact .inl ⟨rfl,.inl rfl⟩
  cases i using Fin.cases with
  | zero =>
    have t : Zero (tl y) := fun j => suffixEq j.succ (by simp)
    exact .inr (act.imp (fun h => zero_all h t) (fun h => ⟨h,t⟩))
  | succ i =>
    exact .inl ⟨congrArg Fin.val (prefixEq 0 (by simp)),.inr ⟨i,
      fun j lt => prefixEq _ (Fin.succ_lt_succ_iff.mpr lt),act,
      fun j lt => suffixEq _ (Fin.succ_lt_succ_iff.mpr lt)⟩⟩

/-- A finite sequence of bags of cardinality at most k, with nonempty
interval occurrences for each vertex and a common bag for each edge.
The bag bound is one larger than the corresponding pathwidth bound. -/
def PathBags (E : V → V → Prop) (k : Nat) :=
  ∃ (n : Nat) (bag : Nat → V → Prop),
    (∀ x, ∃ t < n, bag t x) ∧
    (∀ x i j k, i ≤ j → j ≤ k → k < n → bag i x → bag k x → bag j x) ∧
    (∀ x y, E x y → ∃ t < n, bag t x ∧ bag t y) ∧
    ∀ t < n, ∃ label : V → Nat, (∀ x, bag t x → label x < k) ∧
      ∀ x y, bag t x → bag t y → label x = label y → x = y

private structure Layout (b a : Nat) where
  n : Nat
  pos : 0 < n
  bag : Nat → Digits b a → Prop
  first : ∀ x, Zero x → bag 0 x
  cover : ∀ x, ∃ t < n, bag t x
  interval : ∀ x i j k, i ≤ j → j ≤ k → k < n → bag i x → bag k x → bag j x
  edge : ∀ x y, Step x y → ∃ t < n, bag t x ∧ bag t y
  label : Nat → Digits b a → Nat
  small : ∀ t x, bag t x → label t x < 2*b+1
  inj : ∀ t x y, bag t x → bag t y → label t x = label t y → x = y


private theorem mod_le {i j n : Nat} (l : i ≤ j) (h : i/n = j/n) : i%n ≤ j%n := by
  have a := Nat.div_add_mod i n
  have b := Nat.div_add_mod j n
  rw [h] at a
  omega

private theorem slot_lt {n t i : Nat} (hi : i < a) (ht : t < n) :
    n*i+t < a*n := by
  rw [Nat.mul_comm a]
  have u := Nat.mul_le_mul_left n hi
  rw [Nat.mul_succ] at u
  omega

namespace Layout
private def group (L : Layout b a) (t : Nat) (x : Digits (b+1) a) :=
  (hd x = t / L.n ∧ L.bag (t % L.n) (tl x)) ∨ Zero x ∨
    (hd x = t / L.n + 1 ∧ Zero (tl x))

private theorem grouped (L : Layout b a) (t : Nat) {x : Digits (b+1) a}
    (ht : t < L.n) (hx : L.bag t (tl x)) : L.group (L.n * hd x + t) x := by
  apply Or.inl
  simp [Nat.mul_add_div L.pos,Nat.div_eq_of_lt ht,Nat.mod_eq_of_lt ht,hx]

private theorem contiguous (L : Layout b a) {x : Digits (b+1) a} {i j k : Nat}
    (ij : i ≤ j) (jk : j ≤ k) (p : L.group i x) (q : L.group k x) : L.group j x := by
  have a : i / L.n ≤ j / L.n := Nat.div_le_div_right ij
  have b : j / L.n ≤ k / L.n := Nat.div_le_div_right jk
  have last := Nat.mod_lt k L.pos
  rcases p with ⟨pi,bi⟩|z|⟨pi,zi⟩ <;> try exact .inr (.inl z)
  · rcases q with ⟨qk,bk⟩|z|⟨qk,_⟩
    · exact .inl ⟨by omega,L.interval _ _ _ _ (mod_le ij (by omega))
        (mod_le jk (by omega)) last bi bk⟩
    · exact .inr (.inl z)
    · omega
  · rcases q with ⟨qk,bk⟩|z|⟨qk,_⟩
    · by_cases eq : j / L.n = k / L.n
      · exact .inl ⟨by omega,L.interval _ 0 _ _ (Nat.zero_le _)
          (mod_le jk eq) last (L.first _ zi) bk⟩
      exact .inr (.inr ⟨by omega,zi⟩)
    · exact .inr (.inl z)
    · exact .inr (.inr ⟨by omega,zi⟩)


open Classical in
private noncomputable def slot (L : Layout b a) (t : Nat) (x : Digits (b+1) a) : Nat :=
  if Zero x then 0 else
    if hd x = t/L.n then L.label (t%L.n) (tl x) + 2 else 1

private theorem slot_cases (L : Layout b a) {t : Nat} {x : Digits (b+1) a}
    (p : L.group t x) :
    (Zero x ∧ L.slot t x = 0) ∨
    (hd x = t/L.n+1 ∧ Zero (tl x) ∧ L.slot t x = 1) ∨
    (hd x = t/L.n ∧ L.bag (t%L.n) (tl x) ∧
      L.slot t x = L.label (t%L.n) (tl x) + 2) := by
  by_cases z : Zero x
  · exact .inl ⟨z,by simp [slot,z]⟩
  rcases p with ⟨h,b⟩|u|⟨h,b⟩
  · exact .inr (.inr ⟨h,b,by simp [slot,z,h]⟩)
  · contradiction
  · exact .inr (.inl ⟨h,b,by simp [slot,z,h]⟩)

private theorem injective (L : Layout b a) {t : Nat} {x y : Digits (b+1) a}
    (p : L.group t x) (q : L.group t y) (e : L.slot t x = L.slot t y) : x = y := by
  rcases L.slot_cases p with ⟨z,e₁⟩|⟨h,z,e₁⟩|⟨h,w,e₁⟩ <;>
    rcases L.slot_cases q with ⟨u,e₂⟩|⟨k,u,e₂⟩|⟨k,v,e₂⟩ <;> try omega
  · exact zero_eq z u
  · exact digits_ext (h.trans k.symm) (zero_eq z u)
  · exact digits_ext (h.trans k.symm) (L.inj _ _ _ w v (by omega))

private noncomputable def add (L : Layout b a) (positive : 0 < a) : Layout (b+1) a where
  n := a*L.n
  pos := Nat.mul_pos positive L.pos
  bag := L.group
  first x z := .inr (.inl z)
  cover x := by
    obtain ⟨t,ht,u⟩ := L.cover (tl x)
    exact ⟨_,slot_lt (x 0).isLt ht,L.grouped t ht u⟩
  interval _ _ _ _ ij jk _ p q := L.contiguous ij jk p q
  edge x y s := by
    rcases cases_step s with ⟨h,w⟩|z|⟨h,z⟩
    · obtain ⟨t,ht,u,v⟩ := L.edge _ _ w
      exact ⟨_,slot_lt (x 0).isLt ht,L.grouped t ht u,by unfold hd at h; rw [h]; exact L.grouped t ht v⟩
    · obtain ⟨t,ht,u⟩ := L.cover (tl x)
      exact ⟨_,slot_lt (x 0).isLt ht,L.grouped t ht u,.inr (.inl z)⟩
    · obtain ⟨t,ht,u⟩ := L.cover (tl x)
      refine ⟨_,slot_lt (x 0).isLt ht,L.grouped t ht u,.inr (.inr ⟨?_,z⟩)⟩
      simpa [hd,Nat.mul_add_div L.pos,Nat.div_eq_of_lt ht] using h
  label := L.slot
  small t x p := by
    rcases L.slot_cases p with ⟨_,e⟩|⟨_,_,e⟩|⟨_,u,e⟩ <;> try omega
    have := L.small _ _ u
    omega
  inj _ _ _ := L.injective

private noncomputable def build (positive : 0 < a) : (b : Nat) → Layout b a
  | 0 => ⟨1,by decide,fun _ _ => True,fun _ _ => trivial,fun _ => ⟨0,by decide,trivial⟩,
      fun _ _ _ _ _ _ _ _ _ => trivial,fun _ _ _ => ⟨0,by decide,trivial,trivial⟩,
      fun _ _ => 0,fun _ _ _ => by decide,fun _ _ _ _ _ _ => funext fun j => Fin.elim0 j⟩
  | b+1 => (build positive b).add positive

end Layout


theorem path_bound (pos : 0 < a) (E : V → V → Prop) (q : V → Fin C)
    (d : V → Digits b a)
    (inj : ∀ x y, q x = q y → d x = d y → x = y)
    (ok : ∀ x y, E x y → Step (d x) (d y)) :
    PathBags E ((2*b+1)*C) := by
  let L := Layout.build pos b
  refine ⟨L.n,fun i x => L.bag i (d x),fun x => L.cover _,fun x => L.interval _,
    fun x y e => L.edge _ _ (ok x y e),?_⟩
  intro t _
  refine ⟨fun x => C * L.label t (d x) + (q x).val,
    fun x u => slot_lt (L.small _ _ u) (q x).isLt,?_⟩
  intro x y u v eq
  have posC : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) (q x).isLt
  have l := congrArg (· / C) eq
  simp [Nat.mul_add_div posC,Nat.div_eq_of_lt (q x).isLt,Nat.div_eq_of_lt (q y).isLt] at l
  exact inj x y (Fin.ext (by dsimp only at eq; rw [l] at eq; omega)) (L.inj _ _ _ u v l)

/-- Paths entirely inside the induced subgraph on A. -/
inductive Inside (E : V → V → Prop) (A : V → Prop) : V → V → Prop
  | start {x} : A x → Inside E A x x
  | more {x y z} : Inside E A x y → E y z → A z → Inside E A x z

/-- On a strongly connected set, the existence of an internal edge
is equivalent to the existence of a directed cycle, including loops. -/
def CyclicComponent (E : V → V → Prop) (A : V → Prop) :=
  (∀ x y, A x → A y → Inside E A x y) ∧ ∃ x y, A x ∧ A y ∧ E x y

/-- Cycle rank ≤ n on A. Every strongly connected cyclic induced
subgraph must allow a first vertex deletion leaving rank ≤ n-1.
At rank zero there must be no such subgraph. We quantify over all
these sets, without requiring maximality. -/
def RankOn (E : V → V → Prop) : Nat → (V → Prop) → Prop
  | 0, A => ∀ B, (∀ x, B x → A x) → CyclicComponent E B → False
  | n+1, A => ∀ B, (∀ x, B x → A x) → CyclicComponent E B →
      ∃ z, B z ∧ RankOn E n (fun x => B x ∧ x ≠ z)

def CycleRankLE (E : V → V → Prop) (n : Nat) := RankOn E n (fun _ => True)

variable {E : V → V → Prop} {A B : V → Prop} {n : Nat}

theorem RankOn.sub (r : RankOn E n A) (sub : ∀ x, B x → A x) :
    RankOn E n B := by
  cases n <;> rw [RankOn] at r ⊢ <;>
    exact fun D h => r D fun x d => sub x (h x d)

theorem RankOn.weaken (r : RankOn E n A) : RankOn E (n+1) A := by
  induction n generalizing A with
  | zero =>
    rw [RankOn] at r
    rw [RankOn]
    exact fun D sub cyc => False.elim (r D sub cyc)
  | succ n ih =>
    rw [RankOn] at r
    rw [RankOn]
    intro D sub cyc
    obtain ⟨x,h,a⟩ := r D sub cyc
    exact ⟨x,h,ih a⟩

theorem RankOn.add (z : V) (r : RankOn E n (fun x => A x ∧ x ≠ z)) :
    RankOn E (n+1) A := by
  rw [RankOn]
  intro D sub cyc
  by_cases h : D z
  · exact ⟨z,h,r.sub (fun x p => ⟨sub x p.1,p.2⟩)⟩
  have up := r.weaken
  rw [RankOn] at up
  exact up D (fun x p => ⟨sub x p,fun e => h (e ▸ p)⟩) cyc


theorem RankOn.remove (k : Nat) (key : V → Nat)
    (lt : ∀ x, A x → B x → key x < k)
    (inj : ∀ x y, A x → B x → A y → B y → key x = key y → x = y)
    (r : RankOn E n (fun x => A x ∧ ¬B x)) : RankOn E (n+k) A := by
  induction k generalizing A with
  | zero =>
    exact r.sub fun x h => ⟨h,fun hx => Nat.not_lt_zero _ (lt _ h hx)⟩
  | succ k ih =>
    by_cases h : ∃ z, A z ∧ B z ∧ key z = k
    · obtain ⟨z,az,bz,hz⟩ := h
      apply RankOn.add z
      refine ih (A := fun x => A x ∧ x ≠ z) ?_ ?_ ?_
      · intro x hx bx
        have := lt x hx.1 bx
        have ne : key x ≠ key z := fun e => hx.2 (inj x z hx.1 bx az bz e)
        omega
      · exact fun x y hx bx hy by' => inj x y hx.1 bx hy.1 by'
      · exact r.sub fun _ p => ⟨p.1.1,p.2⟩
    · apply RankOn.weaken
      refine ih (fun x hx bx => ?_) inj r
      have := lt x hx bx
      have : key x ≠ k := fun e => h ⟨x,hx,bx,e⟩
      omega

theorem Inside.mono {x y : V} (p : Inside E A x y) (f : V → Nat)
    (h : ∀ u v, A u → A v → E u v → f u ≤ f v) : A y ∧ f x ≤ f y := by
  induction p with
  | start a => exact ⟨a,Nat.le_refl _⟩
  | more _ e a ih => exact ⟨a,Nat.le_trans ih.2 (h _ _ ih.1 a e)⟩

theorem RankOn.partition (f : V → Nat)
    (mono : ∀ x y, A x → A y → E x y → f x ≤ f y)
    (groups : ∀ i, RankOn E n (fun x => A x ∧ f x = i)) : RankOn E n A := by
  have one (D : V → Prop) (sub : ∀ x, D x → A x) (cyc : CyclicComponent E D) :
      ∃ i, ∀ x, D x → A x ∧ f x = i := by
    obtain ⟨z,_,p,_⟩ := cyc.2
    have le (x y) (a : D x) (b : D y) := ((cyc.1 x y a b).mono f
      (fun u v c d => mono u v (sub _ c) (sub _ d))).2
    exact ⟨f z,fun x dx => ⟨sub _ dx,Nat.le_antisymm (le x z dx p) (le z x p dx)⟩⟩
  cases n <;> rw [RankOn] <;> intro D sub cyc <;> obtain ⟨i,p⟩ := one D sub cyc <;>
    have h := groups i <;> rw [RankOn] at h <;> exact h D p cyc

theorem rank_bound_on (E : V → V → Prop) (q : V → Fin C)
    (d : V → Digits b a) (A : V → Prop)
    (inj : ∀ x y, A x → A y → q x = q y → d x = d y → x = y)
    (ok : ∀ x y, A x → A y → E x y → Step (d x) (d y)) :
    RankOn E ((b+1)*C) A := by
  induction b generalizing A with
  | zero =>
    rw [Nat.succ_mul,Nat.zero_mul]
    refine RankOn.remove (B := fun _ => True) C (fun x => (q x).val)
      (fun x _ _ => (q x).isLt) ?_ ?_
    · exact fun x y hx _ hy _ e => inj x y hx hy (Fin.ext e) (funext fun j => Fin.elim0 j)
    · rw [RankOn]
      rintro D sub ⟨_,x,_,u,_⟩
      exact (sub x u).2 trivial
  | succ b ih =>
    rw [Nat.succ_mul]
    refine RankOn.remove (B := fun x => Zero (d x)) C (fun x => (q x).val)
      (fun x _ _ => (q x).isLt) ?_ ?_
    · exact fun x y hx zx hy zy e => inj x y hx hy (Fin.ext e) (zero_eq zx zy)
    apply RankOn.partition (fun x => hd (d x))
    · intro x y ax ay e
      rcases cases_step (ok _ _ ax.1 ay.1 e) with ⟨eq,_⟩|z|⟨up,_⟩
      · exact Nat.le_of_eq eq
      · exact False.elim (ay.2 z)
      · exact Nat.le_of_lt (Nat.lt_of_succ_le (Nat.le_of_eq up.symm))
    intro i
    apply ih (fun x => tl (d x))
    · exact fun x y ax ay e t => inj x y ax.1.1 ay.1.1 e (digits_ext (ax.2.trans ay.2.symm) t)
    intro x y ax ay e
    rcases cases_step (ok _ _ ax.1.1 ay.1.1 e) with ⟨_,s⟩|z|⟨_,s⟩
    · exact s
    · exact False.elim (ay.1.2 z)
    · exact step_zero s

theorem bounds (pos : 0 < a) (E : V → V → Prop) (q : V → Fin C)
    (d : V → Digits b a)
    (inj : ∀ x y, q x = q y → d x = d y → x = y)
    (ok : ∀ x y, E x y → Step (d x) (d y)) :
    PathBags E ((2*b+1)*C) ∧ CycleRankLE E ((b+1)*C) :=
  ⟨path_bound pos E q d inj ok,rank_bound_on E q d _ (fun x y _ _ => inj x y)
    (fun x y _ _ => ok x y)⟩


/-- Conventional recursion restricted to the maximal strongly connected
components with at least one internal edge. Singleton components lacking
a loop have rank zero and can consequently be ignored. -/
def MaximalIn (E : V → V → Prop) (A D : V → Prop) :=
  (∀ x, D x → A x) ∧ CyclicComponent E D ∧
    ∀ B, (∀ x, D x → B x) → (∀ x, B x → A x) → CyclicComponent E B → ∀ x, B x → D x

def ComponentRankOn (E : V → V → Prop) : Nat → (V → Prop) → Prop
  | 0, A => ∀ D, MaximalIn E A D → False
  | n+1, A => ∀ D, MaximalIn E A D →
      ∃ z, D z ∧ ComponentRankOn E n (fun x => D x ∧ x ≠ z)

theorem Inside.lift {x y : V} (p : Inside E A x y) (sub : ∀ v, A v → B v) :
    Inside E B x y := by
  induction p with
  | start a => exact .start (sub _ a)
  | more _ e a ih => exact .more ih e (sub _ a)

theorem Inside.append {x y z : V} (p : Inside E A x y) (q : Inside E A y z) :
    Inside E A x z := by
  induction q with
  | start => exact p
  | more _ e a ih => exact .more ih e a

theorem maximal_extension (sub : ∀ x, B x → A x) (cyc : CyclicComponent E B) :
    ∃ D, MaximalIn E A D ∧ ∀ x, B x → D x := by
  obtain ⟨z,t,hz,ht,e⟩ := cyc.2
  let D (x : V) := ∃ H, (∀ u, H u → A u) ∧ CyclicComponent E H ∧ H z ∧ H x
  have incl (x) (hx : B x) : D x := ⟨B,sub,cyc,hz,hx⟩
  refine ⟨D,⟨?_,⟨?_,z,t,incl z hz,incl t ht,e⟩,?_⟩,incl⟩
  · rintro x ⟨_,i,_,_,h⟩
    exact i _ h
  · rintro x y ⟨H,j,c,k,u⟩ ⟨J,g,d,l,v⟩
    exact ((c.1 _ _ u k).lift (B := D) (fun _ a => ⟨H,j,c,k,a⟩)).append
      ((d.1 _ _ l v).lift fun _ a => ⟨J,g,d,l,a⟩)
  · exact fun H h i a x b => ⟨H,i,a,h z (incl _ hz),b⟩

theorem rank_iff_components : RankOn E n A ↔ ComponentRankOn E n A := by
  induction n generalizing A with
  | zero =>
    rw [RankOn,ComponentRankOn]
    constructor
    · exact fun h D d => h D d.1 d.2.1
    intro h B sub cyc
    obtain ⟨D,d,_⟩ := maximal_extension sub cyc
    exact h D d
  | succ n ih =>
    rw [RankOn,ComponentRankOn]
    constructor
    · intro h D d
      obtain ⟨z,hz,r⟩ := h D d.1 d.2.1
      exact ⟨z,hz,ih.mp r⟩
    intro h B sub cyc
    obtain ⟨D,d,i⟩ := maximal_extension sub cyc
    obtain ⟨z,_,bound⟩ := h D d
    have r := ih.mpr bound
    by_cases hz : B z
    · exact ⟨z,hz,r.sub (fun x p => ⟨i _ p.1,p.2⟩)⟩
    obtain ⟨x,_,a,_⟩ := cyc.2
    exact ⟨x,a,r.sub (fun y p => ⟨i _ p.1,fun e => hz (e ▸ p.1)⟩)⟩

end Index.Limit.Graph
