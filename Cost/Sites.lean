import Cost.Table

/-! The declaration witness counts a set of actual input addresses.
No multiplicity and no padding past the first declared payment. -/
namespace Cost

abbrev Node := List Bool
abbrev Monadic := Node → Prop

def AtMost (Z : Monadic) (b : Nat) :=
  ∃ xs : List Node, xs.length ≤ b ∧ ∀ x, Z x → x ∈ xs

namespace Game
variable {G : Game} (t : G.Tree) (T : G.Table) (s : G.Trace)

def Trace.node (s : G.Trace) (n : Nat) : Node := (s.v n).1.1
def operation (i : Nat) := action t T (s.v i).1 (s.a i)

/-- Targets of payments among the first n edges with no subsequent reset. -/
def Paid (n : Nat) (x : Node) :=
  ∃ i < n, operation t T s i = .pay ∧ x = s.node (i+1) ∧
    ∀ j, i < j → j < n → operation t T s j ≠ .reset

def sites : Nat → List Node
  | 0 => []
  | i+1 => match operation t T s i with
    | .skip => sites i
    | .pay => s.node (i+1) :: sites i
    | .reset => []

theorem mem_sites (n : Nat) (x : Node) : x ∈ sites t T s n ↔ Paid t T s n x := by
  induction n with
  | zero => simp [sites,Paid]
  | succ n ih =>
    have cases' : Paid t T s (n+1) x ↔
        (operation t T s n = .pay ∧ x = s.node (n+1)) ∨
        (operation t T s n ≠ .reset ∧ Paid t T s n x) := by
      constructor
      · rintro ⟨i,hi,pay,eq,rest⟩
        by_cases e : i = n
        · subst i; exact .inl ⟨pay,eq⟩
        · exact .inr ⟨rest n (by omega) (by omega),
            i,by omega,pay,eq,fun j hj lt => rest j hj (by omega)⟩
      · rintro (⟨pay,eq⟩ | ⟨keep,i,hi,pay,eq,rest⟩)
        · exact ⟨n,by omega,pay,eq,by intros; omega⟩
        · refine ⟨i,by omega,pay,eq,?_⟩
          intro j hj lt
          by_cases h : j = n
          · exact h.symm ▸ keep
          · exact rest j hj (by omega)
    rw [cases',sites]
    cases operation t T s n <;> simp [ih]

variable {t T s} {p : G.Pos}

theorem sites_spec {n} (start : s.v 0 = (p,0)) (path : ∀ i < n, Live t T s i) :
    (sites t T s n).Nodup ∧ (sites t T s n).length = (s.v n).2 / 2 ∧
    ∀ x ∈ sites t T s n, x.length ≤ (s.node n).length := by
  induction n with
  | zero => simp [sites,start]
  | succ n ih =>
    obtain ⟨nd,len,short⟩ := ih (fun i hi => path i (by omega))
    have edge := (path n (by omega)).2.2
    have depth : (s.node (n+1)).length = (s.node n).length+1 := by
      simp [Trace.node,edge,advance,dest]
    have count : (s.v (n+1)).2 / 2 = (operation t T s n).act ((s.v n).2 / 2) := by
      rw [edge]
      exact Op.charge _ _
    have fresh : s.node (n+1) ∉ sites t T s n :=
      fun h => by have := short _ h; omega
    rw [count,sites]
    cases operation t T s n with
    | reset => simp [Op.act]
    | skip =>
      exact ⟨nd,len,fun x hx => by have := short x hx; omega⟩
    | pay =>
      refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [len,Op.act],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | old
      · exact Nat.le_refl _
      · have := short x old; omega

theorem paid_iff {n b : Nat} (start : s.v 0 = (p,0)) (path : ∀ i < n, Live t T s i) :
    AtMost (Paid t T s n) b ↔ (s.v n).2 / 2 ≤ b := by
  obtain ⟨nd,len,_⟩ := sites_spec start path
  rw [← len]
  constructor
  · rintro ⟨xs,le,sub⟩
    exact Nat.le_trans (nd.length_le_of_subset (l₂ := xs)
      (fun x hx => sub x ((mem_sites ..).mp hx))) le
  · exact fun h => ⟨_,h,fun _ => (mem_sites ..).mpr⟩

/-- Semantic witness relation for the last existential set. -/
def Witness (t : G.Tree) (T : G.Table) (p : G.Pos) (Z : Monadic) :=
  AnswerWith t T p (fun s n => ∀ x, Z x ↔ Paid t T s n x)

theorem witness_iff {b : Nat} :
    Answer t T p b ↔ ∃ Z, Witness t T p Z ∧ AtMost Z b := by
  constructor
  · rintro ⟨s,start,w⟩
    have empty : AtMost (fun _ => False) b := ⟨[],Nat.zero_le _,by simp⟩
    rcases w with done | ⟨n,path,last,mark,cap⟩ | inf
    · exact ⟨_,⟨s,start,.inl done⟩,empty⟩
    · have all (i) (hi : i < n+1) : Live t T s i := by
        by_cases h : i = n
        · exact h.symm ▸ last
        · exact (path i (by omega)).1
      exact ⟨Paid t T s (n+1),⟨s,start,.inr (.inl
        ⟨n,path,last,mark,fun _ => Iff.rfl⟩)⟩,(paid_iff start all).mpr cap⟩
    · exact ⟨_,⟨s,start,.inr (.inr inf)⟩,empty⟩
  · rintro ⟨Z,⟨s,start,w⟩,le⟩
    refine ⟨s,start,?_⟩
    rcases w with done | ⟨n,path,last,mark,eq⟩ | inf
    · exact .inl done
    · have all (i) (hi : i < n+1) : Live t T s i := by
        by_cases h : i = n
        · exact h.symm ▸ last
        · exact (path i (by omega)).1
      have e : Z = Paid t T s (n+1) := funext fun x => propext (eq x)
      exact .inr (.inl ⟨n,path,last,mark,(paid_iff start all).mp (e ▸ le)⟩)
    · exact .inr (.inr inf)

theorem table_set_iff {b : Nat} :
    Wins t b p ↔ ∀ T, Valid t T → ∃ Z, Witness t T p Z ∧ AtMost Z b := by
  simp only [marked_iff,witness_iff]

end Game
end Cost
