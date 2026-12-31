import Cost.MachineEncode

/-! Reconstruction from arbitrary full binary inputs passing the
structural safety test and the finite-chain condition. Only fields
on live rounds and columns inside their lengths matter. -/
namespace Cost.Machine.Shape
open Index Row Row.Binary

variable {α : Type}

def slotAt (u : Address) (h : Nat) := along u h ++ [true]
def markAt (u : Address) (e : Mark) := slotAt u e.slot ++ [!e.yes]
def rowAt (r : Addr) := r.foldl (fun u e => markAt u e ++ [false]) [false]

theorem rowAt_snoc (r : Addr) (e : Mark) :
    rowAt (r ++ [e]) = markAt (rowAt r) e ++ [false] := by simp [rowAt]

def Symbol.restart : Symbol α → Bool
  | .row b => b
  | _ => false

def Symbol.halts : Symbol α → Bool
  | .mark _ _ s => s
  | _ => false

def Symbol.flag : Symbol α → Bool
  | .cell _ f _ => f
  | _ => false

def Symbol.data [Inhabited α] : Symbol α → Pair α
  | .cell _ _ a => a
  | _ => default

variable (t : Full α)
def starts (r : Addr) := (t (rowAt r)).restart

open Classical in
noncomputable def widthAt (r : Addr) :=
  if h : ∃ n, t (along (rowAt r) n) = .finish then (Round.least_nat h).choose else 0

theorem width_spec (r : Addr) (chains : Chains t)
    (origin : ∃ b, t (rowAt r) = .row b) :
    t (along (rowAt r) (widthAt t r)) = .finish ∧
    ∀ h, t (along (rowAt r) h) = .finish → widthAt t r ≤ h := by
  obtain ⟨b,eq⟩ := origin
  have ex := chains _ b eq
  rw [widthAt,dite_eq_left ex]
  exact (Round.least_nat ex).choose_spec

variable [Inhabited α]

noncomputable def parse : Tree (α × Bool) where
  len r := widthAt t r
  bot r h := (t (along (rowAt r) h)).data.1
  top r h := (t (along (rowAt r) h)).data.2
  flag r h := (t (along (rowAt r) h)).flag
  stop r e := (t (markAt (rowAt r) e)).halts = true

def Aligned (u : Address) : Node → Prop
  | .start => u = []
  | .row r => u = rowAt r
  | .cell r h => u = along (rowAt r) h ∧ ∃ b, t (rowAt r) = .row b
  | .slot r h => u = slotAt (rowAt r) h
  | .mark r e => u = markAt (rowAt r) e
  | _ => True

variable {t} {u : Address} {v : Node}

theorem aligned_child (d : Bool) (atU : Aligned t u v)
    (same : t u = emit (parse t) (starts t) v) :
    Aligned t (u ++ [d]) (child (parse t) v d) := by
  cases v with
  | start => cases d <;> subst_vars <;> trivial
  | row r =>
    change u = rowAt r at atU
    subst u
    cases d with
    | false => exact ⟨rfl,_,same⟩
    | true => trivial
  | cell r h =>
    obtain ⟨rfl,origin⟩ := atU
    by_cases inside : h < (parse t).len r
    · cases d with
      | false =>
        simp only [child,inside,↓reduceIte]
        exact ⟨(along_succ ..).symm,origin⟩
      | true => simp [child,inside,Aligned,slotAt]
    · simp [child,inside,Aligned]
  | slot r h =>
    change u = slotAt (rowAt r) h at atU
    subst u
    cases d <;> cases h <;> simp [child,Aligned,markAt]
  | mark r e =>
    change u = markAt (rowAt r) e at atU
    subst u
    cases d with
    | true => trivial
    | false =>
      by_cases halts : (parse t).stop r e <;> simp [child,Aligned,halts,rowAt_snoc]
  | pad | stop => cases d <;> trivial

theorem same_symbol (chains : Chains t) (align : Aligned t u v)
    (reach : reachable (parse t) v) (ok : good (expected (parse t) v) (t u) = true) :
    t u = emit (parse t) (starts t) v := by
  cases v with
  | start | pad | stop => cases h : t u <;> simp [h,expected,good,emit] at ok ⊢
  | row r =>
    change u = rowAt r at align
    subst u
    cases h : t (rowAt r) <;> simp [h,expected,good,emit,starts,Symbol.restart] at ok ⊢
  | slot r h =>
    cases l : t u <;> simp [l,expected,good,emit] at ok ⊢
    exact ok.symm
  | mark r e =>
    change u = markAt (rowAt r) e at align
    subst u
    cases l : t (markAt (rowAt r) e) <;> simp [l,expected,good,emit,parse,Symbol.halts] at ok ⊢
    exact ⟨ok.1.symm,ok.2.1.symm⟩
  | cell r h =>
    obtain ⟨rfl,origin⟩ := align
    have le : h ≤ widthAt t r := reach.2
    have spec := width_spec t r chains origin
    rcases Nat.lt_or_eq_of_le le with lt|eq
    · have ne : t (along (rowAt r) h) ≠ .finish :=
        fun e => Nat.not_le_of_lt lt (spec.2 h e)
      cases l : t (along (rowAt r) h) <;>
        simp [l,expected,good,emit,parse,lt,Symbol.flag,Symbol.data] at ok ne ⊢
      all_goals first | exact ok.symm | contradiction
    · subst h
      simpa [emit,parse] using spec.1

theorem reconstruct (ok : structural.Accepts t) (chains : Chains t) :
    t = encode (parse t) (starts t) := by
  have inv (u : Address) :
      phase t u = expected (parse t) (node (parse t) u) ∧ Aligned t u (node (parse t) u) := by
    induction u using snoc_induction with
    | root => exact ⟨rfl,rfl⟩
    | child u d ih =>
      have valid : good (phase t u) (t u) = true := ok u
      rw [ih.1] at valid
      have same := same_symbol chains ih.2 (reached _ _) valid
      rw [advance_phase,child_eq,ih.1]
      exact ⟨by rw [same,expected_step],aligned_child d ih.2 same⟩
  funext u
  have valid : good (phase t u) (t u) = true := ok u
  rw [(inv u).1] at valid
  exact same_symbol chains (inv u).2 (reached _ _) valid

omit [Inhabited α] in
theorem local_of_encoded {T : Tree (α × Bool)} {restart : Addr → Bool}
    (ok : structural.Accepts (encode T restart)) : Local T := by
  have test (u : Address) :
      good (expected T (node T u)) (emit T restart (node T u)) = true := by
    rw [← phase_encode T restart]
    exact ok u
  constructor
  · intro r live
    obtain ⟨u,atU⟩ := live_at live
    have h := test (along u 0)
    rw [cell_at atU _ (Nat.zero_le _)] at h
    by_cases zero : T.len r = 0
    · simp [expected,emit,zero,good] at h
    · omega
  · intro r e live valid stop
    obtain ⟨u,atU⟩ := live_at live
    have mark := via_slot (cell_slot (cell_at atU _ (Nat.le_of_lt valid.1)) valid.1) valid
    have h := test (markAt u e)
    rw [markAt,slotAt,mark] at h
    apply (unit_iff ..).mp
    simpa [expected,emit,good,stop] using h

theorem structural_iff (t : Full α) :
    structural.Accepts t ∧ Chains t ↔
      ∃ (T : Tree (α × Bool)) (restart : Addr → Bool), Local T ∧ t = encode T restart := by
  constructor
  · rintro ⟨ok,chains⟩
    have eq := reconstruct ok chains
    rw [eq] at ok
    exact ⟨_,_,local_of_encoded ok,eq⟩
  · rintro ⟨T,restart,loc,rfl⟩
    exact ⟨encode_shape loc _,encode_chains T restart⟩

theorem safety_iff (A : Scans α) (t : Full α) :
    (safety A).Accepts t ∧ Chains t ↔
      ∃ (T : Tree (α × Bool)) (restart : Addr → Bool), Local T ∧ Reads A T restart ∧ t = encode T restart := by
  constructor
  · rintro ⟨ok,chains⟩
    have st := ((structural.both_iff t (scans A)).mp ok).1
    obtain ⟨T,restart,loc,rfl⟩ := (structural_iff t).mp ⟨st,chains⟩
    exact ⟨_,_,loc,(encode_safety A loc restart).mp ok,rfl⟩
  · rintro ⟨T,restart,loc,reads,rfl⟩
    exact ⟨(encode_safety A loc restart).mpr reads,encode_chains T restart⟩

end Cost.Machine.Shape
