import Index.Tables

/-! All minimal indices modulo even translation. A pair stores the
lower endpoint and the difference between the endpoints. -/
namespace Index.Table
variable {l : Nat}

private theorem sampled (p : Nat → Nat) :
    MaxEven p ↔ ∃ j, p j % 2 = 0 ∧ (∀ n, ∃ i ≥ n, p i = p j) ∧
      ∃ n, ∀ i ≥ n, p i ≤ p j := by
  constructor
  · rintro ⟨d,h,r,b⟩
    obtain ⟨j,_,e⟩ := r 0
    exact ⟨j,by rw [e]; exact ⟨h,r,b⟩⟩
  · rintro ⟨j,h,r,b⟩
    exact ⟨_,h,r,b⟩

private theorem rename (X : Table l) (a w : Nat) (p : Fin X.states → Nat)
    (bounds : ∀ i, a ≤ p i ∧ p i ≤ a+w)
    (par : ∀ i, p i % 2 = X.priority.get i % 2)
    (ord : ∀ i j, p i ≤ p j ↔ X.priority.get i ≤ X.priority.get j) :
    ∃ B, equivalentIn B X a w := by
  let A := { X.read with priority := p }
  refine ⟨write A,(eq_read ..).mp ?_⟩
  rw [read_write]
  refine ⟨bounds,fun t => ?_⟩
  have eq (i j) : p i = p j ↔ X.priority.get i = X.priority.get j := by
    rw [Nat.le_antisymm_iff,ord,ord,Nat.le_antisymm_iff]
  apply exists_congr
  intro ρ
  change Factor.Addr → Fin X.states at ρ
  apply and_congr_right
  intro _
  apply forall_congr'
  intro d
  change MaxEven (fun i => p (ρ (Factor.Odd.pref d i))) ↔
    MaxEven (fun i => X.priority.get (ρ (Factor.Odd.pref d i)))
  simp only [sampled,par,eq,ord]

def feasible (X : Table l) (a w : Nat) := ∃ B, equivalentIn B X a w

theorem translate {X : Table l} {a b w : Nat} (par : a%2 = b%2)
    (ok : X.feasible a w) : X.feasible b w := by
  obtain ⟨A,bounds,eq⟩ := ok
  obtain ⟨B,h,u⟩ := rename A b w (fun i => b+(A.priority.get i-a))
    (by intro i; have := bounds i; omega) (by intro i; have := bounds i; omega)
    (by intro i j; have := bounds i; have := bounds j; omega)
  exact ⟨B,h,fun t => (u t).trans (eq t)⟩


private def count (d : Nat) (xs : List Nat) := (xs.filter (· < d)).length

private theorem count_strict {d e : Nat} (lt : d < e) (xs : List Nat) (mem : d ∈ xs) :
    count d xs < count e xs := by
  have mono (ys : List Nat) : count d ys ≤ count e ys := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x ys ih =>
      unfold count at *
      simp only [List.filter_cons,decide_eq_true_eq]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have h := mono xs
    rcases List.mem_cons.mp mem with rfl|u
    · simpa [count,lt] using Nat.lt_succ_of_le h
    · specialize ih u
      unfold count at *
      simp only [List.filter_cons,decide_eq_true_eq]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem short (X : Table l) (a : Nat) : X.feasible a (2*X.states+1) := by
  let r (d : Nat) := a + 2 * count d X.priority.toList + (d+a)%2
  have strict (i j) (h : X.priority.get i < X.priority.get j) :
      r (X.priority.get i) < r (X.priority.get j) := by
    have mem : X.priority.get i ∈ X.priority.toList :=
      List.mem_iff_get.mpr ⟨⟨i.val,by simp⟩,by simp [Vector.getElem_toList]; rfl⟩
    have := count_strict h _ mem
    unfold r
    omega
  apply rename X a _ (fun i => r (X.priority.get i))
  · intro i
    have bound : count (X.priority.get i) X.priority.toList ≤ X.states := by
      unfold count
      exact Nat.le_trans (List.length_filter_le ..) (by simp)
    unfold r
    omega
  · intro i; unfold r; omega
  · intro i j
    rcases Nat.lt_trichotomy (X.priority.get i) (X.priority.get j) with h|h|h
    · have := strict i j h; omega
    · rw [h]; simp
    · have := strict j i h; omega


/-- Minimal under interval inclusion. Translating the interval by
an even number preserves both feasibility and minimality. -/
def minimal (X : Table l) (a w : Nat) :=
  X.feasible a w ∧ ∀ b v, a ≤ b → b+v ≤ a+w → X.feasible b v → w ≤ v

private theorem enlarge {X : Table l} {a b w v : Nat}
    (left : a ≤ b) (right : b+v ≤ a+w) (ok : X.feasible b v) : X.feasible a w := by
  obtain ⟨B,h,eq⟩ := ok
  exact ⟨B,fun i => by have := h i; omega,eq⟩

private theorem minimal_succ (X : Table l) (a w : Nat) :
    X.minimal a (w+1) ↔ X.feasible a (w+1) ∧ ¬ X.feasible a w ∧ ¬ X.feasible (a+1) w := by
  constructor
  · rintro ⟨ok,h⟩
    exact ⟨ok,fun u => Nat.not_succ_le_self w (h _ _ (by omega) (by omega) u),
      fun u => Nat.not_succ_le_self w (h _ _ (by omega) (by omega) u)⟩
  · rintro ⟨ok,h,g⟩
    refine ⟨ok,?_⟩
    intro b v left right yes
    by_cases small : v ≤ w
    · by_cases eq : b = a
      · exact False.elim (h (enlarge left (by omega) yes))
      · exact False.elim (g (enlarge (by omega) (by omega) yes))
    omega

theorem minimal_translate {X : Table l} {a b w : Nat} (par : a%2 = b%2)
    (ok : X.minimal a w) : X.minimal b w := by
  cases w with
  | zero => exact ⟨translate par ok.1,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ w =>
    rw [minimal_succ] at ok ⊢
    exact ⟨translate par ok.1,fun u => ok.2.1 (translate par.symm u),
      fun u => ok.2.2 (translate (by omega) u)⟩

def minimalTest (X : Table l) (a w : Nat) :=
  X.indexTest a w && (w == 0 ||
    (!X.indexTest a (w-1) && !X.indexTest ((a+1)%2) (w-1)))

theorem minimal_iff (X : Table l) (a w : Nat) :
    X.minimalTest a w = true ↔ X.minimal a w := by
  cases w with
  | zero =>
    simp [minimalTest,index_iff,minimal,feasible]
  | succ w =>
    have e : X.feasible ((a+1)%2) w ↔ X.feasible (a+1) w :=
      ⟨translate (by omega),translate (by omega)⟩
    rw [minimal_succ,← e]
    simp [minimalTest,feasible,← Bool.not_eq_true,index_iff]

def minimalIndices (X : Table l) : List (Nat × Nat) :=
  [0,1].flatMap fun a => ((List.range (2*X.states+2)).filter
    (X.minimalTest a)).map (fun w => (a,w))

theorem minimalIndices_iff (X : Table l) (a w : Nat) :
    (a,w) ∈ X.minimalIndices ↔ a ≤ 1 ∧ X.minimal a w := by
  have bound (m : X.minimal a w) : w < 2*X.states+2 := by
    by_cases h : 2*X.states+1 ≤ w
    · have := m.2 a _ (Nat.le_refl _) (Nat.add_le_add_left h a) (short X a)
      omega
    omega
  simp only [minimalIndices,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_filter,List.mem_range,minimal_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨b,h,v,⟨_,m⟩,rfl,rfl⟩
    exact ⟨by omega,m⟩
  · rintro ⟨h,m⟩
    exact ⟨a,by omega,w,⟨bound m,m⟩,rfl,rfl⟩


/-- The output gives a canonical interval and a witness table for each
minimal index, even when the input table has no states. -/
def minimalAutomata (X : Table l) : List ((Nat × Nat) × Table l) :=
  X.minimalIndices.map fun p => (p,(X.reindex p.1 p.2).getD X)

theorem minimalAutomata_sound (X : Table l) (a w : Nat) (B : Table l)
    (h : ((a,w),B) ∈ X.minimalAutomata) :
    a ≤ 1 ∧ X.minimal a w ∧ B.equivalentIn X a w := by
  obtain ⟨p,hp,e⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  obtain ⟨one,m⟩ := (minimalIndices_iff ..).mp hp
  refine ⟨one,m,?_⟩
  have ok := X.reindex_spec a w
  cases h : X.reindex a w with
  | none => rw [h] at ok; exact (ok m.1).elim
  | some A => rw [h] at ok; exact ok

theorem minimalAutomata_iff (X : Table l) (a w : Nat) :
    (∃ B, ((a%2,w),B) ∈ X.minimalAutomata) ↔ X.minimal a w := by
  constructor
  · rintro ⟨B,h⟩
    exact minimal_translate (by omega) (minimalAutomata_sound X _ _ B h).2.1
  · intro h
    have mem := (X.minimalIndices_iff (a%2) w).mpr ⟨by omega,minimal_translate (by omega) h⟩
    exact ⟨_,List.mem_map_of_mem (f := fun p : Nat × Nat =>
      (p,(X.reindex p.1 p.2).getD X)) mem⟩

end Index.Table
