import Cost.ProjectionCuts

namespace Cost.Projection
open Index Index.Round Index.Sharp
variable {l : Nat} {T : WordTable l}

abbrev Pool (T : WordTable l) := B.Q T → Bool

def successors (x : Fin l) (P : Pool T) : Pool T :=
  fun b => B.test _ (.fin _) (fun a => P a && skip T a x b)

def empty (P : Pool T) : Bool := !(B.test _ (.fin _) P)

@[simp] theorem successor_iff {x : Fin l} {P : Pool T} {b : B.Q T} :
    successors x P b = true ↔ ∃ a, P a = true ∧ Skip T a x b := by
  simp [successors,skip_iff]

@[simp] theorem not_empty {P : Pool T} :
    empty P = false ↔ ∃ a, P a = true := by
  simp [empty]

theorem member_not_empty {P : Pool T} {a : B.Q T} (h : P a = true) :
    empty P = false := not_empty.mpr ⟨a,h⟩

private theorem often_listed {Q : Type} {P : Nat → Q → Prop} {xs : List Q}
    (h : Often (fun n => ∃ a ∈ xs, P n a)) :
    ∃ a ∈ xs, Often (fun n => P n a) := by
  induction xs with
  | nil =>
    obtain ⟨n,_,a,he,_⟩ := h 0
    cases he
  | cons a xs ih =>
    by_cases occ : Often (fun n => P n a)
    · exact ⟨a,List.mem_cons_self,occ⟩
    obtain ⟨k,hk⟩ := not_often occ
    obtain ⟨b,hb,ho⟩ := ih (fun n => by
      obtain ⟨j,hj,b,hb,hP⟩ := h (max k n)
      rcases List.mem_cons.mp hb with rfl | htail
      · exact False.elim (hk j (by omega) hP)
      · exact ⟨j,by omega,b,htail,hP⟩)
    exact ⟨b,List.mem_cons_of_mem _ hb,ho⟩

private theorem often_fin {P : Nat → Fin n → Prop}
    (h : Often (fun i => ∃ a, P i a)) : ∃ a, Often (fun i => P i a) := by
  obtain ⟨a,_,ha⟩ := often_listed (xs := List.finRange n) (fun i => by
    obtain ⟨j,hj,a,ha⟩ := h i
    exact ⟨j,hj,a,List.mem_finRange a,ha⟩)
  exact ⟨a,ha⟩

/-- A skip-only segment starting at an absolute input cut. -/
inductive SkipPath (T : WordTable l) (s : Nat → Fin l) :
    Nat → B.Q T → Nat → B.Q T → Prop
  | empty (i a) : SkipPath T s i a 0 a
  | cons {i a j b c} : Skip T a (s i) b →
      SkipPath T s (i+1) b j c → SkipPath T s i a (j+1) c

theorem SkipPath.snoc {s : Nat → Fin l} {i a j b c}
    (path : SkipPath T s i a j b) (last : Skip T b (s (i+j)) c) :
    SkipPath T s i a (j+1) c := by
  induction path with
  | empty i a => exact .cons last (.empty _ _)
  | @cons i a j b c step path ih =>
    exact .cons step (ih (by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using last))

private def Continues (T : WordTable l) (s : Nat → Fin l) (i : Nat) (a : B.Q T) :=
  Often (fun n => ∃ b, SkipPath T s i a n b)

private theorem Continues.next {s : Nat → Fin l} {i a} (can : Continues T s i a) :
    ∃ b, Skip T a (s i) b ∧ Continues T s (i+1) b := by
  have move : Often (fun n => ∃ b, Skip T a (s i) b ∧ ∃ c, SkipPath T s (i+1) b n c) := by
    intro n
    obtain ⟨j,hj,c,path⟩ := can (n+1)
    cases path with
    | empty => omega
    | cons h trail => exact ⟨_,by omega,_,h,_,trail⟩
  obtain ⟨b,good⟩ := often_fin move
  obtain ⟨_,_,step,_⟩ := good 0
  exact ⟨b,step,fun n => by
    obtain ⟨j,hj,_,path⟩ := good n
    exact ⟨j,hj,path⟩⟩

private theorem Continues.path {s : Nat → Fin l} {i a} (can : Continues T s i a) :
    ∃ q : Nat → B.Q T, q 0 = a ∧ ∀ n, Skip T (q n) (s (i+n)) (q (n+1)) := by
  let S n := { b : B.Q T // Continues T s (i+n) b }
  have step (n) (q : S n) : ∃ b : S (n+1), Skip T q.val (s (i+n)) b.val := by
    obtain ⟨b,h,can⟩ := q.property.next
    exact ⟨⟨b,can⟩,h⟩
  let path : ∀ n, S n := Nat.rec (motive := S) ⟨a,can⟩ (fun n q => (step n q).choose)
  exact ⟨fun n => (path n).val,rfl,fun n => (step n (path n)).choose_spec⟩

/-- Without another load, a nonempty tracked pool at every cut
supplies a genuine infinite skip path from the loaded pool. -/
theorem pool_path {s : Nat → Fin l} {P : Nat → Pool T} {i : Nat}
    (keep : ∀ n ≥ i, P (n+1) = successors (s n) (P n))
    (nonempty : ∀ n ≥ i, empty (P n) = false) :
    ∃ q : Nat → B.Q T, P i (q 0) = true ∧
      ∀ n, Skip T (q n) (s (i+n)) (q (n+1)) := by
  have covers (n : Nat) (b : B.Q T) (mem : P (i+n) b = true) :
      ∃ a, P i a = true ∧ SkipPath T s i a n b := by
    induction n generalizing b with
    | zero => exact ⟨b,mem,.empty i b⟩
    | succ n ih =>
      change P (i+n+1) b = true at mem
      rw [keep (i+n) (by omega),successor_iff] at mem
      obtain ⟨a,ha,step⟩ := mem
      obtain ⟨start,hs,path⟩ := ih a ha
      exact ⟨start,hs,path.snoc step⟩
  have all : Often (fun n => ∃ a, P i a = true ∧ ∃ b, SkipPath T s i a n b) := by
    intro n
    obtain ⟨b,hb⟩ := not_empty.mp (nonempty (i+n) (by omega))
    obtain ⟨a,ha,path⟩ := covers n b hb
    exact ⟨n,Nat.le_refl _,a,ha,b,path⟩
  obtain ⟨a,good⟩ := often_fin all
  obtain ⟨_,_,ha,_⟩ := good 0
  obtain ⟨q,hq,path⟩ := Continues.path (T := T) (i := i) (a := a)
    (fun n => by obtain ⟨j,hj,_,path⟩ := good n; exact ⟨j,hj,path⟩)
  exact ⟨q,hq.symm ▸ ha,path⟩

end Cost.Projection
