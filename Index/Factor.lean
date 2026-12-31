import Std

/-! Factor games of §6. The optimized proof concludes in Index.Assembly. -/
namespace Index.Factor

abbrev Addr := List Bool

/-- Labels are lo through lo + width inclusive. Replies have identities, even
when several of them lead to the same child and state. -/
structure Game where
  letters : Nat
  states : Nat
  moves : Nat
  replies : Nat
  colors : Nat
  lo : Nat
  width : Nat
  enabled : Fin letters → Fin states → Fin moves → Bool
  source : Fin letters → Fin states → Fin moves → Fin colors
  listed : Fin letters → Fin states → Fin moves → Fin replies → Bool
  dest : Fin letters → Fin states → Fin moves → Fin replies → Bool × Fin states

variable (G : Game)
abbrev Tree := Addr → Fin G.letters
abbrev Pos := Addr × Fin G.states
abbrev Offer := Fin G.moves × Fin (G.width + 1)
abbrev Reply := Fin G.replies
abbrev Step := Pos G × Offer G × Reply G
abbrev History := List (Step G)

variable {G} (t : Tree G)
def enabled (x : Pos G) (a : Offer G) : Prop := G.enabled (t x.1) x.2 a.1
def listed (x : Pos G) (a : Offer G) (r : Reply G) : Prop :=
  G.listed (t x.1) x.2 a.1 r
def nextPos (x : Pos G) (a : Offer G) (r : Reply G) : Pos G :=
  let y := G.dest (t x.1) x.2 a.1 r
  (x.1 ++ [y.1], y.2)

def source (z : Step G) := (G.source (t z.1.1) z.1.2 z.2.1.1).val
def target (z : Step G) := G.lo + z.2.1.2.val

def attains (f : α → Nat) (w : List α) (p : Nat) : Prop :=
  (∃ z ∈ w, f z = p) ∧ ∀ z ∈ w, f z ≤ p

/-- Any interval of a completed history. The two maxima need not coincide in time. -/
def Safe (h : Nat) (w : History G) : Prop :=
  ∀ (p e : Nat) (l r : History G) (blocks : List (History G)),
    p % 2 = 1 → e % 2 = 0 → w = l ++ blocks.flatten ++ r →
    (∀ b ∈ blocks, attains (source t) b p ∧ attains target b e) →
    blocks.length ≤ h

def Parity (π : Nat → Step G) : Prop :=
  ∃ e, e % 2 = 0 ∧ (∀ n, ∃ i ≥ n, target (π i) = e) ∧
    ∃ n, ∀ i ≥ n, target (π i) ≤ e

/-- Full information for Eve. The origin is fixed before choosing her strategy. -/
abbrev Eve (G : Game) := History G → Pos G → Option (Offer G)

/-- Legality will be required at every query with a response. -/
abbrev Table (G : Game) (m : Nat) :=
  Pos G → Fin m → Offer G → Option (Reply G × Fin m)

def Legal {m : Nat} (T : Table G m) : Prop :=
  ∀ x i a, enabled t x a → (∃ r, listed t x a r) →
    ∃ r j, listed t x a r ∧ T x i a = some (r, j)

/-- Use the same notion of reachability for the two one-sided objectives.
The memory is private. A completed step records only public data. -/
inductive Reach {M : Type} (offer : History G → Pos G → Offer G → Prop)
    (answer : Pos G → M → Offer G → Reply G → M → Prop)
    (x₀ : Pos G) (i₀ : M) : History G → Pos G → M → Prop
  | start : Reach offer answer x₀ i₀ [] x₀ i₀
  | extend {w x i a r j} : Reach offer answer x₀ i₀ w x i →
      enabled t x a → offer w x a → listed t x a r → answer x i a r j →
      Reach offer answer x₀ i₀ (w ++ [(x,a,r)]) (nextPos t x a r) j

def Infinite {M : Type} (reach : History G → Pos G → M → Prop)
    (π : Nat → Step G) : Prop :=
  ∀ n, ∃ x i, reach ((List.range n).map π) x i

/-- At every reached history Eve has to offer an enabled move. If that move
has no response, this history is a success and contributes no extra pair. -/
def EveWins (x₀ : Pos G) (h : Nat) : Prop :=
  ∃ σ : Eve G,
    let reach := Reach t (fun w x a => σ w x = some a)
      (fun _ _ _ _ _ => True) x₀ ()
    (∀ w x i, reach w x i → Safe t h w ∧ ∃ a, enabled t x a ∧ σ w x = some a) ∧
    ∀ π, Infinite reach π → Parity π

/-- Exclude safe terminal successes and safe accepting infinite plays.
If no move is enabled then Eve has lost. -/
def Spoils {m : Nat} (T : Table G m) (i₀ : Fin m) (x₀ : Pos G) (h : Nat) : Prop :=
  let reach := Reach t (fun _ _ _ => True)
    (fun x i a r j => T x i a = some (r,j)) x₀ i₀
  (∀ w x i, reach w x i → Safe t h w → ∀ a, enabled t x a → ∃ r, listed t x a r) ∧
  ∀ π, Infinite reach π → (∀ n, Safe t h ((List.range n).map π)) → ¬ Parity π

def Works (G : Game) (m : Nat) (f : Nat → Nat) : Prop :=
  0 < m ∧ (∀ a b, a ≤ b → f a ≤ f b) ∧
  ∃ i₀ : Fin m, ∀ (tree : Tree G) (R : Pos G → Prop) (h : Nat),
    (∀ x, R x → ¬ EveWins tree x (f h)) →
      ∃ T : Table G m, Legal tree T ∧ ∀ x, R x → Spoils tree T i₀ x h

def SimultaneousSpoiling : Prop := ∀ G, ∃ m f, Works G m f
end Index.Factor
