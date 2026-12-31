import Cost.Machine
import Cost.Cycle

/-! Regular witnesses for the lower bound. The root is a restart from
configuration n-1 to configuration zero. Every mark advances to the
next row, independently of its slot and of any common instruction. -/
namespace Cost.Machine
open Row Index.Round
variable {α C : Type}
variable (M : System α C) (x j n : Nat)

/-- Encode the full configuration stream. Row tests and the game
itself only inspect columns strictly below the width. -/
def timed (s : Nat) : Track α :=
  fun h => (M.col (M.run x j s) h, decide (h = s))

def outgoing (i : Nat) := timed M x j (i % n)
def incoming (i : Nat) := timed M x j (if i % n = 0 then n-1 else i % n - 1)
def resets (r : Addr) := decide (r.length % n = 0)

theorem outgoing_periodic (i : Nat) : outgoing M x j n (i+n) = outgoing M x j n i := by
  simp [outgoing]

theorem incoming_periodic (i : Nat) : incoming M x j n (i+n) = incoming M x j n i := by
  simp [incoming]

variable {n M x j} {E : Inputs}

theorem timed_marker {s : Nat} (lt : s < n) :
    Marker n (timed M x j s) s := ⟨lt,fun _ _ => rfl⟩

theorem matching (hn : 1 ≤ n) (i h : Nat) :
    outgoing M x j n i h = incoming M x j n (i+1) h := by
  have sm := Nat.mod_lt i hn
  unfold outgoing incoming
  rw [← Nat.mod_add_mod i n 1]
  rcases Nat.lt_or_eq_of_le sm with lt|eq
  · rw [Nat.mod_eq_of_lt lt]
    simp
  · rw [show i % n + 1 = n from eq, Nat.mod_self]
    simp [show n-1 = i % n by omega]

theorem cycle_good (hn : 1 ≤ n) (e : E x j) (run : Runs M x j n) (i : Nat) :
    Good M E n (incoming M x j n i) (outgoing M x j n i) (decide (i % n = 0)) := by
  have sm := Nat.mod_lt i hn
  by_cases zero : i % n = 0
  · simp only [incoming,outgoing,zero,decide_true,↓reduceIte]
    refine ⟨run (n-1) (by omega),fun _ => ?_,by simp⟩
    exact ⟨timed_marker (by omega), timed_marker hn, x, j, e, fun _ _ => rfl⟩
  · simp only [incoming,outgoing,zero,decide_false,↓reduceIte]
    refine ⟨run (i%n-1) (by omega), by simp, fun _ => ?_⟩
    have eq : i % n - 1 + 1 = i % n := by omega
    refine ⟨⟨i%n-1,timed_marker (by omega),by rw [eq]; exact timed_marker sm⟩,?_⟩
    have step : M.step (M.run x j (i % n - 1)) = M.run x j (i % n) := by
      rw [← System.run,Nat.succ_eq_add_one,eq]
    have passes := M.passes _ n (run (i%n-1) (by omega)) hn
    rw [step] at passes
    exact passes

theorem resets_often (hn : 1 ≤ n) (r : Nat → Addr) (e : Nat → Mark)
    (path : ∀ i, r (i+1) = r i ++ [e i]) :
    Often (fun i => resets n (r i) = true) := by
  have len (i : Nat) : (r i).length = (r 0).length + i := by
    induction i with
    | zero => rfl
    | succ i ih => simp [path,ih,Nat.add_assoc]
  intro cut
  let d := (r 0).length
  have big := Nat.le_mul_of_pos_right (d+cut) hn
  refine ⟨(d+cut)*n - d,by omega,?_⟩
  dsimp only [resets]
  rw [len]
  change decide ((d+((d+cut)*n-d)) % n = 0) = true
  rw [Nat.add_sub_of_le (by omega), Nat.mul_mod_left]
  rfl

/-- Includes the width-one witness. The same completion of the
restart prefix works throughout the tree. The count is exact at
every restart, including the first one. -/
theorem witness (hn : 1 ≤ n) (e : E x j) (run : Runs M x j n) :
    ∃ T : Tree (α × Bool), Guarded T (resets n) ∧ Domain M T (resets n) E ∧
      Nonempty (Public T n) ∧ Regular T (resets n) ∧
      (∀ b, G M T (resets n) b ↔ min j n ≤ b) := by
  obtain ⟨T,g,⟨pub⟩,bot,top,reg⟩ :=
    Row.cycle n hn (incoming M x j n) (outgoing M x j n) (matching hn)
      (incoming_periodic M x j n) (outgoing_periodic M x j n)
  have gd : Guarded T (resets n) := ⟨g,fun r es _ _ => resets_often hn r es⟩
  have root : resets n [] = true := by simp [resets]
  refine ⟨T,gd,⟨root,?_⟩,⟨pub⟩,reg,?_⟩
  · intro r hr
    rw [pub.width r hr,bot,top]
    exact cycle_good hn e run r.length
  · have c (r : Addr) (lr : Live T r) (rr : resets n r = true) :
        count M (T.top r) (T.len r) = min j n := by
      rw [pub.width r lr,top]
      apply Initial.count_eq (x := x)
      have eq := of_decide_eq_true rr
      intro h _
      rw [outgoing,eq]
      rfl
    intro b
    constructor
    · intro small
      rw [← c [] .root root]
      exact small gd [] .root root
    · intro le _ r lr rr
      rw [c r lr rr]
      exact le

end Cost.Machine
