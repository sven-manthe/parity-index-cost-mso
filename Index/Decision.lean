import Index.Separation

/-! Ordinary index reduces to separation from a complement. -/
namespace Index
variable {l : Nat}

def Realizes (X : Aut l) (lo w : Nat) (B : Aut l) :=
  B.inside lo w ∧ ∀ t, B.accepts t ↔ X.accepts t

def HasIndex (X : Aut l) (lo w : Nat) := ∃ B, Realizes X lo w B

namespace Library
variable (L : Library) (X Y : Aut l) (lo w : Nat)

def decideSeparation : Decidable (Separable X Y lo w) :=
  decidable_of_iff _ (L.separation_iff X Y lo w)

/-- For ordinary index use the complement of the given language as
negative examples. The choice of a second presentation inside the
separation test is immaterial. -/
theorem realizes_iff (B : Aut l) :
    Realizes X lo w B ↔ Separates X (L.complement.build X) lo w B := by
  simp only [Separates,L.complement.correct,Classical.not_not,Realizes]
  exact ⟨fun ⟨a,h⟩ => ⟨a,fun t => (h t).mpr,fun t => (h t).mp⟩,
    fun ⟨a,u,v⟩ => ⟨a,fun t => ⟨v t,u t⟩⟩⟩

theorem index_reduction :
    HasIndex X lo w ↔ Separable X (L.complement.build X) lo w :=
  exists_congr (L.realizes_iff X lo w)

def indexTest := L.separationTest X (L.complement.build X) lo w

theorem index_iff : L.indexTest X lo w = true ↔ HasIndex X lo w :=
  (L.separation_iff ..).trans (L.index_reduction X lo w).symm

def decideIndex : Decidable (HasIndex X lo w) :=
  decidable_of_iff _ (L.index_iff X lo w)

end Library
end Index
