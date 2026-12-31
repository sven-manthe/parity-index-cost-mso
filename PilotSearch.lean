import PilotSize
import PilotCandidates

/-! Bounded search including synthesis. A scan keeps the first
successful table and returns zero just when the list is exhausted. -/
namespace Pilot.Finite
open Index
open scoped Classical

def answer {l : Nat} (P : Table l → Prop) (z : Nat) :=
  (z = 0 ∧ ¬∃ A, P A) ∨ ∃ A, P A ∧ z = table A + 1

private noncomputable def scan {l : Nat} (P : Table l → Prop) (xs : List (Table l)) :=
  xs.foldr (fun A z => if P A then table A + 1 else z) 0

private theorem scan_spec {l : Nat} (P : Table l → Prop) (xs : List (Table l)) :
    (scan P xs = 0 ∧ ∀ A ∈ xs, ¬P A) ∨
    ∃ A ∈ xs, P A ∧ scan P xs = table A + 1 := by
  induction xs with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons A xs ih =>
    have eq : scan P (A::xs) = if P A then table A + 1 else scan P xs := rfl
    rw [eq]
    by_cases h : P A
    · exact .inr ⟨A,List.mem_cons_self,h,ite_eq_left h⟩
    rw [ite_eq_right h]
    rcases ih with ⟨z,no⟩|⟨B,hb,g,t⟩
    · exact .inl ⟨z,by simp [h]; exact no⟩
    · exact .inr ⟨B,List.mem_cons_of_mem _ hb,g,t⟩

variable {X : Type 1} {e : X → Store} {n : Nat} {l lo w : X → Nat}

def Solves (e : X → Store) (n : Nat) (P : ∀ x, Table (l x) → Prop) :=
  ∃ f, Builds e n f ∧ ∀ x, answer (P x) (f x)

theorem Solves.decision {P : ∀ x, Table (l x) → Prop} (h : Solves e n P) :
    Judges e n (fun x => ∃ A, P x A) := by
  obtain ⟨f,u,spec⟩ := h
  apply judge (Tests.neg (u.equal (constant 0)))
  intro x
  rcases spec x with ⟨eq,no⟩|⟨A,ok,eq⟩
  · simp [eq,no]
  · have yes : ∃ A, P x A := ⟨A,ok⟩
    simp [eq,yes]

private def pool (l lo w k : Nat) :=
  (List.range (k+1)).flatMap (fun j => candidates l j lo w)

private theorem listPool {k : X → Nat} (u : Builds e n l) (v : Builds e n lo)
    (r : Builds e n w) (s : Builds e n k) :
    Listed e n (fun x => (pool (l x) (lo x) (w x) (k x)).map table) := by
  simp only [pool,List.map_flatMap]
  apply flats _ (Games.range s.succ)
  intro Y d m p h y z
  exact candidate_codes (h u) z (h v) (h r)

private theorem choose (P : ∀ x, Table (l x) → Prop) (xs : ∀ x, List (Table (l x)))
    (data : Listed e n (fun x => (xs x).map table))
    (ok : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ T : ∀ y, Table (l (p y)), Builds d m (fun y => table (T y)) →
      Judges d m (fun y => P (p y) (T y))) :
    Builds e n (fun x => scan (P x) (xs x)) := by
  apply folds xs (fun _ => table) (fun _ => id)
    (fun x T z => if P x T then table T + 1 else z) (fun _ => 0) data (constant 0)
  intro Y d m p h T z t b
  have yes := ok p h T t
  apply (Builds.add (Builds.mul yes t.succ) (Builds.mul (Tests.neg yes) b)).congr
  intro y
  by_cases accept : P (p y) (T y) <;> simp [accept]

theorem search {size : X → Nat} (u : Builds e n l) (v : Builds e n lo)
    (r : Builds e n w) (s : Major e n size) (P : ∀ x, Table (l x) → Prop)
    (ok : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ T : ∀ y, Table (l (p y)), Builds d m (fun y => table (T y)) →
      Judges d m (fun y => P (p y) (T y)))
    (ext : ∀ x (A B : Table (l x)), (∀ t, B.accepts t ↔ A.accepts t) → P x A → P x B)
    (witness : ∀ x, (∃ T, T.inside (lo x) (w x) ∧ P x T) →
      ∃ T : Table (l x), T.states = size x ∧ T.inside (lo x) (w x) ∧ P x T) :
    Solves e n (fun x T => T.inside (lo x) (w x) ∧ P x T) := by
  obtain ⟨k,b,le⟩ := s
  refine ⟨_,choose P _ (listPool u v r b) ok,fun x => ?_⟩
  rcases scan_spec (P x) (pool (l x) (lo x) (w x) (k x)) with ⟨z,no⟩|⟨B,h,p,z⟩
  · refine .inl ⟨z,fun a => ?_⟩
    obtain ⟨A,eq,inside,good⟩ := witness x a
    obtain ⟨C,c,same⟩ := complete A inside
    have mem : A.states ∈ List.range (k x+1) :=
      List.mem_range.mpr (eq.symm ▸ Nat.lt_succ_of_le (le x))
    exact no C (List.mem_flatMap.mpr ⟨A.states,mem,c⟩) (ext x A C same good)
  · obtain ⟨_,_,b⟩ := List.mem_flatMap.mp h
    exact .inr ⟨B,⟨sound b,p⟩,z⟩

variable {A B : ∀ x, Table (l x)}

theorem solve_index (ta : Builds e n (fun x => table (A x)))
    (i : Builds e n lo) (j : Builds e n w) :
    Solves e n (fun x T => T.equivalentIn (A x) (lo x) (w x)) := by
  apply search (alphabet ta) i j (reindex ta i j)
    (fun x T => ∀ t, T.accepts t ↔ (A x).accepts t)
  · intro Y d m p h T t
    apply ((inclusion t (h ta)).and (inclusion (h ta) t)).congr
    intro y
    exact ⟨fun z a => ⟨z.1 a,z.2 a⟩,fun z => ⟨fun a => (z a).mp,fun a => (z a).mpr⟩⟩
  · exact fun _ _ _ e g t => (e t).trans (g t)
  intro x yes
  have spec := (A x).reindex_spec (lo x) (w x)
  cases eq : (A x).reindex (lo x) (w x) with
  | none => rw [eq] at spec; exact (spec yes).elim
  | some T => rw [eq] at spec; exact ⟨T,Table.reindex_size _ _ _ _ eq,spec⟩

theorem solve_separation (ta : Builds e n (fun x => table (A x)))
    (tb : Builds e n (fun x => table (B x))) (i : Builds e n lo) (j : Builds e n w) :
    Solves e n (fun x T => T.separates (A x) (B x) (lo x) (w x)) := by
  apply search (alphabet ta) i j (separator ta tb i j)
    (fun x T => (∀ t, (A x).accepts t → T.accepts t) ∧ (∀ t, T.accepts t → ¬(B x).accepts t))
  · intro Y d m p h T t
    exact (inclusion (h ta) t).and (disjoint t (h tb))
  · exact fun _ _ _ e g => ⟨fun t ht => (e t).mpr (g.1 t ht),fun t ht => g.2 t ((e t).mp ht)⟩
  intro x yes
  have spec := (A x).separate_spec (B x) (lo x) (w x)
  cases eq : (A x).separate (B x) (lo x) (w x) with
  | none => rw [eq] at spec; exact (spec yes).elim
  | some T => rw [eq] at spec; exact ⟨T,Table.separate_size _ _ _ _ _ eq,spec⟩

end Pilot.Finite
