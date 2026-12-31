import Index.Bounds
import Index.Dispatch

/-! Section-wise bounds. The state count in the recursive call carries
the pending maximum, while slot identity is private to the outer table. -/
namespace Index.Factor.Optimized

def evens (lo width : Nat) :=
  ((List.range (width+1)).filter (fun i => (lo+i)%2 == 0)).length

def states (q c i : Nat) := q * (c+1)^i
def slots (n : Nat) := n * (2^n-1)
def labels (q c : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => slots (states q c (i+1)) * labels q c i

def radix (n h : Nat) := (4*n+1)*max 1 h + 2
def correction (n d h : Nat) := max (max 1 h) (2 * (radix n h)^d + 2)

theorem states_step (q c i : Nat) : states q c (i+1) = states q c i * (c+1) := by
  simp [states,Nat.pow_succ,Nat.mul_assoc]

theorem room {q c i t : Nat} (hi : i ≤ t) (h : Nat) :
    let v := 2 * states q c i * max 1 h
    v + max 1 h + v + 2 ≤ radix (states q c t) h := by
  have le : states q c i ≤ states q c t :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hi)
  have := Nat.mul_le_mul_right (max 1 h) le
  simp only [radix,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem corr_mono (n d : Nat) {a b : Nat} (le : a ≤ b) :
    correction n d a ≤ correction n d b := by
  have h : max 1 a ≤ max 1 b := by omega
  have k : radix n a ≤ radix n b :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  have := Nat.pow_le_pow_left k d
  unfold correction
  omega

/-- A uniform monomial bound in max(1,h). Its exponent involves only
the source, even though its coefficient can grow with the target. -/
theorem polynomial (n d h : Nat) :
    correction n d h ≤ (2 * (4*n+3)^d + 2) * (max 1 h)^(max 1 d) := by
  let H := max 1 h
  let D := max 1 d
  have hp : H > 0 := by unfold H; omega
  have hd : D ≠ 0 := by unfold D; omega
  have hk : radix n h ≤ (4*n+3) * H := by
    change (4*n+1)*H + 2 ≤ _
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have a := Nat.pow_le_pow_left hk d
  rw [Nat.mul_pow] at a
  have b := Nat.mul_le_mul_left ((4*n+3)^d)
    (Nat.pow_le_pow_right hp (show d ≤ D from Nat.le_max_right _ _))
  have p := Nat.le_self_pow hd H
  change max H (2 * radix n h ^ d + 2) ≤ (2 * (4*n+3)^d + 2) * H^D
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

def targetSize (G : Game) := evens G.lo G.width
def bound (G : Game) : Bounds :=
  let t := targetSize G
  ⟨labels G.states G.colors t + 1,
    correction (states G.states G.colors t) (G.colors/2)⟩

/-- Statement for the optimized argument, including every start in the
losing set. The statement only uses the contiguous palette Fin colors. -/
def SectionSpoiling : Prop :=
  ∀ G : Game, WithInit G (labels G.states G.colors (targetSize G)) (bound G).corr

theorem effective (goal : SectionSpoiling) (G : Game) :
    Works G (bound G).memory (bound G).corr :=
  (goal G).compile (fun _ _ h => corr_mono _ _ h)

theorem sufficient (goal : SectionSpoiling) : SimultaneousSpoiling :=
  fun G => ⟨_,_,effective goal G⟩
end Index.Factor.Optimized
