import Cost.PilotFinite

/-! The two cost formulas in an instance share their number of free
set variables, carried in the outer field of the input code. Each
formula is interpreted on all assignments to those variables. -/
namespace Cost.Computation
open Pilot Pilot.Finite Index Syntax
open scoped Classical

variable {X : Type 1} {e : X → Store} {n : Nat}
    {k : Nat}

def point (p q : Formula Empty k) (b c : Nat) :=
  ∀ t, sat q b t → sat p c t

def dominates (p q : Formula Empty k) := ∀ b, ∃ c, point p q b c
def equivalent (p q : Formula Empty k) := dominates p q ∧ dominates q p

def instanceCode (p q : Formula Empty k) := pair k (pair (code p) (code q))

def query (both : Bool) (z b c : Nat) :=
  ∃ (k : Nat) (p q : Formula Empty k), instanceCode p q = z ∧
    point p q b c ∧ (both = true → point q p b c)

def domination (z : Nat) := ∃ (k : Nat) (p q : Formula Empty k), instanceCode p q = z ∧ dominates p q
def equivalence (z : Nat) := ∃ (k : Nat) (p q : Formula Empty k), instanceCode p q = z ∧ equivalent p q

theorem point_mono {p q : Formula Empty k} {a b c} (le : a ≤ b) (h : point p q c a) :
    point p q c b := fun t s => p.mono le _ (h t s)

theorem instance_inj {m : Nat} {p q : Formula Empty k} {r s : Formula Empty m}
    (eq : instanceCode p q = instanceCode r s) : k = m ∧ code p = code r ∧ code q = code s := by
  simpa only [instanceCode,pair_eq] using eq

theorem on_instance (p q : Formula Empty k) (both : Bool) (b c : Nat) :
    query both (instanceCode p q) b c ↔ point p q b c ∧ (both = true → point q p b c) := by
  constructor
  · rintro ⟨m,r,s,eq,g⟩
    obtain ⟨rfl,u,v⟩ := instance_inj eq
    obtain rfl := code_inj u
    obtain rfl := code_inj v
    exact g
  · exact fun g => ⟨_,p,q,rfl,g⟩

theorem dom_code (p q : Formula Empty k) : domination (instanceCode p q) ↔ dominates p q := by
  constructor
  · rintro ⟨m,r,s,eq,g⟩
    obtain ⟨rfl,u,v⟩ := instance_inj eq
    obtain rfl := code_inj u
    obtain rfl := code_inj v
    exact g
  · exact fun g => ⟨_,p,q,rfl,g⟩

theorem equiv_code (p q : Formula Empty k) : equivalence (instanceCode p q) ↔ equivalent p q := by
  constructor
  · rintro ⟨m,r,s,eq,g⟩
    obtain ⟨rfl,u,v⟩ := instance_inj eq
    obtain rfl := code_inj u
    obtain rfl := code_inj v
    exact g
  · exact fun g => ⟨_,p,q,rfl,g⟩

def good (z : Nat) :=
  Grammar.valid (head z) (head (tail z)) ∧ Grammar.valid (head z) (tail (tail z)) ∧
  pair (head z) (pair (head (tail z)) (tail (tail z))) = z

theorem good_instance (p q : Formula Empty k) : good (instanceCode p q) := by
  simp only [good,instanceCode,head,tail,select_pair]
  exact ⟨⟨p,rfl⟩,⟨q,rfl⟩,trivial⟩

theorem good_test {z : X → Nat} (h : Builds e n z) : Judges e n (fun x => good (z x)) := by
  have g : Judges e n (fun x =>
      pair (head (z x)) (pair (head (tail (z x))) (tail (tail (z x)))) = z x) :=
    judge ((h.head.pair (h.tail.head.pair h.tail.tail)).equal h) (by intro; simp)
  exact (Grammar.validTest h.head h.tail.head).and ((Grammar.validTest h.head h.tail.tail).and g)

theorem point_test {j b c : X → Nat} (p q : ∀ x, Formula Empty (j x))
    (h : Builds e n (fun x => code (p x))) (g : Builds e n (fun x => code (q x)))
    (hb : Builds e n b) (hc : Builds e n c) :
    Judges e n (fun x => point (p x) (q x) (b x) (c x)) :=
  includeTest (formula q g hb) (formula p h hc)

theorem query_machine (both : Bool) : Machine.Decides (query both) := by
  apply decide3
  intro X e n z b c hz hb hc
  apply guarded (good_test hz) _ (by
    rintro x ⟨j,p,q,eq,_⟩
    rw [← eq]; exact good_instance ..)
  intro Y d m a inc ok
  obtain ⟨p,pp⟩ := Classical.axiomOfChoice (fun y => (ok y).1)
  obtain ⟨q,qq⟩ := Classical.axiomOfChoice (fun y => (ok y).2.1)
  have he (y) : instanceCode (p y) (q y) = z (a y) := by
    rw [instanceCode,pp,qq]; exact (ok y).2.2
  have u := (inc hz.tail.head).congr (fun y => (pp y).symm)
  have v := (inc hz.tail.tail).congr (fun y => (qq y).symm)
  have f := point_test p q u v (inc hb) (inc hc)
  have g := point_test q p v u (inc hb) (inc hc)
  cases both
  · apply f.congr
    intro y
    conv => rhs; rw [← he y,on_instance]
    simp
  · apply (f.and g).congr
    intro y
    conv => rhs; rw [← he y,on_instance]
    simp

theorem domination_pi : Machine.PiTwo domination := by
  refine ⟨_,query_machine false,fun z => ?_⟩
  constructor
  · rintro ⟨j,p,q,rfl,g⟩ b
    obtain ⟨c,h⟩ := g b
    exact ⟨c,_,p,q,rfl,h,by simp⟩
  · intro test
    obtain ⟨_,j,p,q,rfl,_⟩ := test 0
    exact ⟨_,p,q,rfl,fun b => ⟨_,((on_instance p q _ _ _).mp (test b).choose_spec).1⟩⟩

theorem equivalence_pi : Machine.PiTwo equivalence := by
  refine ⟨_,query_machine true,fun z => ?_⟩
  constructor
  · rintro ⟨j,p,q,rfl,g,h⟩ b
    obtain ⟨c,v⟩ := g b
    obtain ⟨d,w⟩ := h b
    exact ⟨max c d,_,p,q,rfl,point_mono (Nat.le_max_left ..) v,
      fun _ => point_mono (Nat.le_max_right ..) w⟩
  · intro test
    obtain ⟨_,j,p,q,rfl,_⟩ := test 0
    exact ⟨_,p,q,rfl,fun b => ⟨_,((on_instance p q _ _ _).mp (test b).choose_spec).1⟩,
      fun b => ⟨_,((on_instance p q _ _ _).mp (test b).choose_spec).2 rfl⟩⟩

end Cost.Computation
