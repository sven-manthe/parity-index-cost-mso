import Cost.Row
import Index.CostMachines

namespace Cost.Row
variable {α : Type}

/-- Finite-state generation at round boundaries. Equal states give
the same entire finite row, flags, stopping decisions and extra bit,
and remain equal after any one mark. -/
def Regular (T : Tree α) (extra : Addr → Bool) :=
  ∃ (S : Type) (_ : Index.Listing S) (state : Addr → S), ∀ r r', state r = state r' →
    T.len r = T.len r' ∧ T.bot r = T.bot r' ∧ T.top r = T.top r' ∧
    T.flag r = T.flag r' ∧ T.stop r = T.stop r' ∧ extra r = extra r' ∧
    ∀ e, state (r ++ [e]) = state (r' ++ [e])

end Cost.Row
