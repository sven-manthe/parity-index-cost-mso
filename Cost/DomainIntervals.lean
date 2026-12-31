import Cost.DomainUpper
import Index.Minimal

/-! Interval inclusion and even translation in the domain question.
The second parameter of HasIndex and Every after the lower endpoint
is the difference between the endpoints. -/
namespace Index
variable {l : Nat} {X : Aut l} {a b v w : Nat}

theorem HasIndex.mono (h : HasIndex X a v) (left : b ≤ a) (right : a+v ≤ b+w) :
    HasIndex X b w := by
  obtain ⟨B,r,e⟩ := h
  exact ⟨B,fun q => by have := r q; omega,e⟩

private theorem index_table (X : Aut l) (a w : Nat) :
    HasIndex X a w ↔ (Table.write X).feasible a w := by
  rw [Table.feasible,← Table.index_iff,Table.indexTest,Table.read_write]
  exact (Algorithms.library.index_iff ..).symm

theorem HasIndex.translate (h : HasIndex X a w) (par : a % 2 = b % 2) :
    HasIndex X b w :=
  (index_table ..).mpr (Table.translate par ((index_table ..).mp h))

namespace Domain
variable {P : Aut l}

theorem Every.mono (h : Every P a v) (left : b ≤ a) (right : a+v ≤ b+w) :
    Every P b w :=
  fun X sub => (h X sub).mono left right

theorem Every.translate (h : Every P a w) (par : a % 2 = b % 2) : Every P b w :=
  fun X sub => (h X sub).translate par

theorem every_translate (P : Aut l) (par : a % 2 = b % 2) : Every P a w ↔ Every P b w :=
  ⟨fun h => h.translate par,fun h => h.translate par.symm⟩

theorem every_canonical (P : Aut l) (a w : Nat) : Every P a w ↔ Every P (a%2) w :=
  every_translate P (by omega)

theorem noMixed_zero_two (P : Aut l) (h : (tests P).noMixed) : Every P 0 2 :=
  (noMixed_every P h).mono (by decide) (by decide)

/-- Targets containing an even translation of [1,2], including [0,2]. -/
theorem noMixed_interval (P : Aut l) (h : (tests P).noMixed) (room : 2 ≤ a%2+w) :
    Every P a w :=
  (every_canonical ..).mpr ((noMixed_every P h).mono (by omega) room)

/-- Targets containing an even translation of [1,3]. -/
theorem noDouble_interval (P : Aut l) (h : (tests P).noDouble) (room : 3 ≤ a%2+w) :
    Every P a w :=
  (every_canonical ..).mpr ((noDouble_every P h).mono (by omega) room)

end Domain
end Index
