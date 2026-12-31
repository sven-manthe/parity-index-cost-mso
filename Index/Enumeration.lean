import Std

/-! Enumerate finite functions from a list of possible outputs. -/
namespace Index.Enumeration
variable {α : Type}

def functions (xs : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | n+1 => (functions xs n).flatMap (fun f => xs.map (fun x i => Fin.cases x f i))

theorem all_functions {xs : List α} (all : ∀ x, x ∈ xs) {n : Nat}
    (f : Fin n → α) : f ∈ functions xs n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [functions]
    apply List.mem_flatMap.mpr
    refine ⟨fun i => f i.succ,ih _,List.mem_map.mpr ⟨f 0,all _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

end Index.Enumeration
