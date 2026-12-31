import Index.Search

/-! The semantic lifting lemma. The word conversion in Sharp.Word supplies
a history-deterministic equivalent. We separate its three uniform
implications, using score strictly above a natural number throughout. -/
namespace Index.Factor.Cost
open Word Odd Optimized
variable {G : Game} {m : Nat} {O : Type}

abbrev High (G : Game) (m : Nat) (O : Type) := Input G m → (Nat → O) → Nat → Prop
abbrev Resolver (G : Game) (m : Nat) (O : Type) := List (Symbol G m) → Symbol G m → O

def resolved (σ : Resolver G m O) (s : Input G m) : Nat → O :=
  fun i => σ (pref s i) (s i)

/-- The intended O consists of word transitions. A run scoring above k
is legal and accepting. A word value above k means such a run exists.
The resolver sees the current edge symbol, including its direction. -/
structure Equivalent (high : High G m O) (i : Fin m) : Prop where
  forward : ∀ k, ∃ b, ∀ s, ¬search s i b → ∃ out, high s out k
  backward : ∀ b, ∃ k, ∀ s out, high s out k → ¬search s i b
  causal : ∀ k, ∃ c, ∃ σ : Resolver G m O, ∀ s,
    (∃ out, high s out c) → high s (resolved σ s) k

/-- One simultaneous choice per directed edge. A complete run is
coherent on the entire shared prefix of any two branches. -/
def treeHigh (high : High G m O) (t : Tree G) (R : Pos G → Prop) (T : Table G m) (k : Nat) :=
  ∃ choice : Addr → Bool → O, ∀ δ : Ray,
    high (read t R T (fromRoot δ)) (fun j => choice (pref δ j) (δ j)) k

variable {high : High G m O} {i : Fin m} (eq : Equivalent high i)
include eq

theorem lift_forward (k : Nat) :
    ∃ b, ∀ t R T, ¬Cheap t R T i b → treeHigh high t R T k := by
  obtain ⟨c,σ,resolve⟩ := eq.causal k
  obtain ⟨b,good⟩ := eq.forward c
  refine ⟨b,fun t R T no => ⟨fun a d => σ (history t R T a) (symbol t R T a d),?_⟩⟩
  intro δ
  have large := good (read t R T (fromRoot δ))
    (fun small => no (search_iff.mpr ⟨δ,small⟩))
  have same : (fun j => σ (history t R T (pref δ j)) (symbol t R T (pref δ j) (δ j))) =
      resolved σ (read t R T (fromRoot δ)) := by
    funext j
    rw [history_eq]
    rfl
  rw [same]
  exact resolve _ large

theorem lift_backward (b : Nat) :
    ∃ k, ∀ t R T, treeHigh high t R T k → ¬Cheap t R T i b := by
  obtain ⟨k,small⟩ := eq.backward b
  refine ⟨k,?_⟩
  rintro t R T ⟨choice,score⟩ cheap
  obtain ⟨δ,w⟩ := search_iff.mp cheap
  exact small _ _ (score δ) w

omit eq

abbrev size (G : Game) := labels G.states G.colors (targetSize G)+1

def treeCap (H : High G (size G) O) (t : Tree G) (R : Pos G → Prop) (k : Nat) :=
  ¬∃ T, Legal t T ∧ treeHigh H t R T k

/-- Boundedness on any marked domain, conditional only on the indicated
semantic word interface. No restriction on the markings or trees. -/
theorem lifted_iff {H : High G (size G) O} (word : Equivalent H 0)
    (X : Tree G → (Pos G → Prop) → Prop) :
    (∃ h, ∀ t R, X t R → gameCap t R h) ↔
    (∃ k, ∀ t R, X t R → treeCap H t R k) := by
  rw [bounded_iff]
  constructor
  · rintro ⟨h,small⟩
    obtain ⟨k,back⟩ := lift_backward word h
    exact ⟨k,fun t R x ⟨T,leg,score⟩ => back t R T score (small t R x T leg)⟩
  · rintro ⟨k,small⟩
    obtain ⟨h,fwd⟩ := lift_forward word k
    exact ⟨h,fun t R x T leg =>
      Classical.byContradiction (fun no => small t R x ⟨T,leg,fwd t R T no⟩)⟩

end Index.Factor.Cost
