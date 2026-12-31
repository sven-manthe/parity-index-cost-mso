import Index.Word

/-! The finite alphabet of responses and its local legality test. The
enumeration is a size-independent algorithm, not a practical search. -/
namespace Index.Factor.Word
open Enumeration
variable {G : Game} {m : Nat}

def outputs (G : Game) (m : Nat) : List (Option (Reply G × Fin m)) :=
  none :: (List.finRange G.replies).flatMap fun r =>
    (List.finRange m).map fun i => some (r,i)

theorem mem_outputs (v : Option (Reply G × Fin m)) : v ∈ outputs G m := by
  cases v with
  | none => exact List.mem_cons_self
  | some v =>
    exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
      ⟨v.1,List.mem_finRange _,List.mem_map.mpr ⟨v.2,List.mem_finRange _,rfl⟩⟩))

def rows (G : Game) (m : Nat) : List (Row G m) :=
  (functions (functions (functions (functions (outputs G m) (G.width+1))
      G.moves) m) G.states).map (fun f q i a => f q i a.1 a.2)

theorem mem_rows (r : Row G m) : r ∈ rows G m :=
  List.mem_map.mpr ⟨fun q i u k => r q i (u,k),
    all_functions (all_functions (all_functions (all_functions mem_outputs))) _,rfl⟩

def localTest (a : Fin G.letters) (row : Row G m) :=
  decide (∀ q : Fin G.states, ∀ i : Fin m, ∀ u : Fin G.moves, ∀ k : Fin (G.width+1),
     G.enabled a q u → (∃ r, G.listed a q u r = true) →
     ∃ r j, G.listed a q u r = true ∧ row q i (u,k) = some (r,j))

def alphabet (G : Game) (m : Nat) (a : Fin G.letters) :=
  (rows G m).filter (localTest a)

def rowAt (T : Table G m) (a : Addr) : Row G m := fun q => T (a,q)

theorem legal_iff (t : Tree G) (T : Table G m) :
    Legal t T ↔ ∀ a, rowAt T a ∈ alphabet G m (t a) := by
  simp only [alphabet,List.mem_filter,mem_rows,true_and,localTest,decide_eq_true_eq]
  exact ⟨fun good a q i u k => good (a,q) i (u,k),fun good x i a =>
    good x.1 x.2 i a.1 a.2⟩

def symbols (G : Game) (m : Nat) : List (Symbol G m) :=
  (List.finRange G.letters).flatMap fun a =>
    (functions [true,false] G.states).flatMap fun marks =>
      (rows G m).flatMap fun row =>
        [⟨a,fun q => marks q,row,false⟩,⟨a,fun q => marks q,row,true⟩]

theorem mem_symbols (s : Symbol G m) : s ∈ symbols G m := by
  obtain ⟨a,marks,row,d⟩ := s
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨marks,all_functions (fun b => by cases b <;> simp) _,
      List.mem_flatMap.mpr ⟨row,mem_rows _,?_⟩⟩⟩
  cases d <;> simp

end Index.Factor.Word
