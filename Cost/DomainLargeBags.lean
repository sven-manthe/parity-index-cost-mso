import Cost.DomainWidth

/-! Connected sets of generator vertices in a rooted tree decomposition.
Their occurrence sets are subtrees. Apply this to all vertices leading
to a fixed destination in at most r steps, thereby covering shortcuts
of length at most r with the enlarged decomposition. -/
namespace Index.Domain
open Factor Round

namespace TreeBags
variable {V : Type} {next : V → Bool → V} {w : Nat}
  (B : TreeBags next w)

def Occurs (R : V → Prop) (u : Addr) := ∃ x, R x ∧ x ∈ B.bag u

/-- Connectivity expressed by propagation of arbitrary predicates
in either direction along edges with both endpoints in R. -/
def Connected (next : V → Bool → V) (R : V → Prop) :=
  ∀ T : V → Prop, (∀ x d, R x → R (next x d) → (T x ↔ T (next x d))) →
    ∀ x y, R x → R y → T x → T y

structure Apex (R : V → Prop) (a : Addr) : Prop where
  here : B.Occurs R a
  above : ∀ u, B.Occurs R u → a <+: u
  between : ∀ u v, a <+: u → u <+: v → B.Occurs R v → B.Occurs R u

theorem ordered {a b u : Addr} (h : a <+: u) (k : b <+: u)
    (le : a.length ≤ b.length) : a <+: b := by
  rcases List.prefix_or_prefix_of_prefix h k with p|p
  · exact p
  · rw [p.eq_of_length_le le]
    exact List.prefix_refl _

theorem apex {R : V → Prop} (some : ∃ x, R x) (conn : Connected next R) :
    ∃ a, B.Apex R a := by
  obtain ⟨x,rx⟩ := some
  obtain ⟨_,⟨y,ry,rfl⟩,minimal⟩ := least_nat
    (p := fun n => ∃ x, R x ∧ (B.top x).length = n) ⟨_,x,rx,rfl⟩
  let a := B.top y
  let T (v : V) := a <+: B.top v ∧
    ∀ b, a <+: b → b <+: B.top v → B.Occurs R b
  have extend {v u} (rv : R v) (tv : T v) (mem : v ∈ B.bag u) :
      a <+: u ∧ ∀ b, a <+: b → b <+: u → B.Occurs R b := by
    have top := B.above v u mem
    refine ⟨tv.1.trans top,?_⟩
    intro b ab bu
    rcases List.prefix_or_prefix_of_prefix bu top with p|p
    · exact tv.2 b ab p
    · exact ⟨v,rv,B.between v b u p bu mem⟩
  have transfer {v z u} (rv : R v) (rz : R z)
      (hv : v ∈ B.bag u) (hz : z ∈ B.bag u) (tv : T v) : T z := by
    obtain ⟨au,all⟩ := extend rv tv hv
    have top := B.above z u hz
    exact ⟨ordered au top (minimal _ ⟨z,rz,rfl⟩),fun b ab p => all b ab (p.trans top)⟩
  have init : T y := by
    refine ⟨List.prefix_refl _,fun b ab ba => ?_⟩
    exact ⟨y,ry,B.between _ _ _ ab ba (B.member _)⟩
  have reach (v) (rv : R v) : T v := by
    refine conn T ?_ y v ry rv init
    intro z d rz rn
    obtain ⟨u,h,k⟩ := B.edge z d
    exact ⟨transfer rz rn h k,transfer rn rz k h⟩
  refine ⟨a,⟨y,ry,B.member _⟩,?_,?_⟩
  · rintro u ⟨v,rv,h⟩
    exact (extend rv (reach v rv) h).1
  · rintro u b au ub ⟨v,rv,h⟩
    exact (extend rv (reach v rv) h).2 u au ub

theorem Apex.depth_le {B : TreeBags next w} {R : V → Prop} {a : Addr}
    (h : B.Apex R a) : a.length ≤ B.depth := by
  obtain ⟨x,_,mem⟩ := h.here
  apply Nat.le_of_not_gt
  intro gt
  rw [B.finite a gt] at mem
  cases mem

/-- If two occurrence subtrees meet, the one whose top is lower
has its top inside the other one. -/
theorem Apex.meet {B : TreeBags next w} {R S : V → Prop} {a b u : Addr}
    (h : B.Apex R a) (k : B.Apex S b) (le : b.length ≤ a.length)
    (r : B.Occurs R u) (s : B.Occurs S u) : B.Occurs S a :=
  k.between a u (ordered (k.above u s) (h.above u r) le) (h.above u r) s

def words : Nat → List Addr
  | 0 => [[]]
  | r+1 => [] :: ((words r).map (false :: ·) ++ (words r).map (true :: ·))

private theorem words_size (r : Nat) : (words r).length = 2^(r+1)-1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [words,List.length_cons,List.length_append,List.length_map,ih]
    rw [Nat.pow_succ 2 (r+1)]
    have := Nat.two_pow_pos (r+1)
    omega

theorem words_mem (r : Nat) (u : Addr) : u ∈ words r ↔ u.length ≤ r := by
  induction r generalizing u with
  | zero => simp [words]
  | succ r ih =>
    rcases u with _|⟨_|_,u⟩ <;> simp [words,ih]

private def leads (next : V → Bool → V) (r : Nat) (y x : V) :=
  ∃ p : Addr, p.length ≤ r ∧ p.foldl next x = y

private theorem leads_self (r : Nat) (y : V) : leads next r y y :=
  ⟨[],Nat.zero_le _,rfl⟩

private theorem leads_connected (r : Nat) (y : V) : Connected next (leads next r y) := by
  intro T edge
  have walk (p : Addr) (x : V) (len : p.length ≤ r) (e : p.foldl next x = y) :
      T x ↔ T y := by
    induction p generalizing x with
    | nil => rw [← e]; rfl
    | cons d p ih =>
      have short : p.length ≤ r := by simp at len; omega
      exact (edge x d ⟨_,len,e⟩ ⟨p,short,e⟩).trans (ih _ short e)
  rintro x z ⟨p,l,h⟩ ⟨q,k,e⟩
  exact ((walk p x l h).trans (walk q z k e).symm).mp

private def enlarged (r : Nat) (u : Addr) :=
  (B.bag u).flatMap fun x => (words r).map fun p => p.foldl next x

private theorem enlarged_iff (r : Nat) (u : Addr) (y : V) :
    y ∈ B.enlarged r u ↔ B.Occurs (leads next r y) u := by
  simp only [enlarged,List.mem_flatMap,List.mem_map,words_mem,Occurs,leads]
  exact exists_congr fun _ => and_comm

private theorem enlarged_size (r : Nat) (u : Addr) :
    (B.enlarged r u).length ≤ (w+1)*(2^(r+1)-1) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (B.size u))
  unfold enlarged
  induction B.bag u with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,words_size,List.length_cons,
      Nat.succ_mul]
    omega

include B in
theorem enlarge (r : Nat) (path : Bool → Addr) (bound : ∀ b, (path b).length ≤ r) :
    Nonempty (TreeBags (fun x b => (path b).foldl next x) ((w+1)*(2^(r+1)-1)-1)) := by
  have ex (y : V) := B.apex ⟨y,leads_self r y⟩ (leads_connected r y)
  obtain ⟨top,ap⟩ := Classical.axiomOfChoice ex
  refine ⟨⟨B.enlarged r,B.depth,?_,?_,top,?_,?_,?_,?_⟩⟩
  · intros u gt
    simp [enlarged,B.finite u gt]
  · intro u
    have := B.enlarged_size r u
    omega
  · intro y
    exact (B.enlarged_iff _ _ _).mpr (ap y).here
  · intro y u mem
    exact (ap y).above u ((B.enlarged_iff _ _ _).mp mem)
  · intro y u v h k mem
    exact (B.enlarged_iff _ _ _).mpr
      ((ap y).between u v h k ((B.enlarged_iff _ _ _).mp mem))
  · intro x b
    exact ⟨B.top x,(B.enlarged_iff _ _ _).mpr ⟨x,leads_self r x,B.member x⟩,
      (B.enlarged_iff _ _ _).mpr ⟨x,⟨path b,bound b,rfl⟩,B.member x⟩⟩

end TreeBags
end Index.Domain
