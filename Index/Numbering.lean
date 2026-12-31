import Index.CostMachines

/-! Number the entries of finite listings, allowing repetitions. -/
namespace Index.Listing
variable {X : Type} (xs : Listing X)
abbrev Id := Fin xs.elems.length
def read (i : xs.Id) := xs.elems.get i
theorem onto (x : X) : ∃ i : xs.Id, xs.read i = x := List.mem_iff_get.mp (xs.covers x)

/-- Use equality only if a program needs to look up an element
produced as an output. Mere input carriers do not require it. -/
def code [DecidableEq X] (x : X) : xs.Id :=
  ⟨xs.elems.idxOf x,List.idxOf_lt_length_iff.mpr (xs.covers x)⟩

@[simp] theorem read_code [DecidableEq X] (x : X) : xs.read (xs.code x) = x := by
  suffices ∀ (l : List X) (h : l.idxOf x < l.length), l[l.idxOf x] = x from this _ _
  intro l
  induction l with
  | nil => simp
  | cons y l ih =>
    by_cases h : x = y
    · subst y; simp
    simp [List.idxOf_cons,Ne.symm h]

end Index.Listing
