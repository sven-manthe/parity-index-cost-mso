import Cost.HardSyntax
import Cost.MachineFormulaHard

/-! The constructor numbers used by the hardness reduction can
also be given as inputs to the cap test. Numbers outside the syntax
of closed two-name matrices are rejected at every threshold. -/
namespace Cost.Syntax.Parse
open Pilot
open Cost.Machine.Shape.Five

def name : Nat → Name
  | 0 => .input
  | 1 => .choice
  | 2 => .query
  | 3 => .path
  | _ => .size

def bit (n : Nat) := decide (n = 1)
@[simp] theorem bit_eq (x : Bool) : bit x.toNat = x := by cases x <;> rfl
@[simp] theorem name_eq (x : Name) : name x.number = x := by cases x <;> rfl

def read : Nat → Nat → FO
  | 0,_ => .member .input false
  | k+1,z =>
    let v := tail z
    match head z with
    | 0 => .member (name (head v)) (bit (tail v))
    | 1 => .successor (bit (head v)) (bit (head (tail v))) (bit (tail (tail v)))
    | 2 => .neg (read k v)
    | 3 => .conj (read k (head v)) (read k (tail v))
    | _ => .ex (bit (head v)) (read k (tail v))

theorem enough (F : FO) {k : Nat} (le : F.number ≤ k) : read k F.number = F := by
  induction F generalizing k with
  | member n x =>
    cases k with
    | zero => have := pair_bounds 0 (pair n.number x.toNat); unfold FO.number at le; omega
    | succ k => simp [read,FO.number]
  | successor d x y =>
    cases k with
    | zero => have := pair_bounds 1 (pair d.toNat (pair x.toNat y.toNat)); unfold FO.number at le; omega
    | succ k => simp [read,FO.number]
  | neg a ih =>
    have h := (pair_bounds 2 a.number).2
    rw [FO.number] at le ⊢
    cases k with
    | zero => omega
    | succ k => simp [read,ih (k := k) (by omega)]
  | conj a b i j =>
    have h := (pair_bounds 3 (pair a.number b.number)).2
    have := pair_bounds a.number b.number
    rw [FO.number] at le ⊢
    cases k with
    | zero => omega
    | succ k => simp [read,i (k := k) (by omega),j (k := k) (by omega)]
  | ex x a ih =>
    have h := (pair_bounds 4 (pair x.toNat a.number)).2
    have := (pair_bounds x.toNat a.number).2
    rw [FO.number] at le ⊢
    cases k with
    | zero => omega
    | succ k => simp [read,ih (k := k) (by omega)]

def free (v : Bool) : FO → Bool
  | .member _ x => x == v
  | .successor _ x y => x == v || y == v
  | .neg a => free v a
  | .conj a b => free v a || free v b
  | .ex x a => x != v && free v a

theorem free_iff (v : Bool) (F : FO) : free v F = true ↔ F.Free v := by
  induction F <;> simp_all [free,FO.Free]

def closed (F : FO) := !(free false F || free true F)

theorem closed_iff (F : FO) : closed F = true ↔ Closed F := by
  rw [closed,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.or_eq_true,free_iff,free_iff]
  exact ⟨fun h v => by cases v; exact fun f => h (.inl f); exact fun f => h (.inr f),
    fun h => fun f => f.elim (h false) (h true)⟩

def parse (z : Nat) := read z z
def valid (z : Nat) := closed (parse z) && decide ((parse z).number = z)

@[simp] theorem roundtrip (F : FO) : parse F.number = F := enough F (Nat.le_refl _)

theorem valid_iff (z : Nat) : valid z = true ↔ IsCode z := by
  rw [valid,Bool.and_eq_true,closed_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨parse z,h⟩,fun ⟨F,h,e⟩ => by subst z; simpa⟩

def test (z b : Nat) := valid z && (Embed.hard (parse z)).fixed b

theorem holds_iff (z : Nat) : Holds z ↔ ∃ b, test z b = true := by
  constructor
  · rintro ⟨F,h,rfl,b,yes⟩
    exact ⟨b,Bool.and_eq_true_iff.mpr ⟨(valid_iff _).mpr ⟨F,h,rfl⟩,by
      rw [roundtrip,Formula.fixed_iff,Embed.hard_iff]; exact yes⟩⟩
  · rintro ⟨b,ok⟩
    obtain ⟨v,h⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨F,cl,rfl⟩ := (valid_iff z).mp v
    rw [roundtrip,Formula.fixed_iff,Embed.hard_iff] at h
    exact ⟨F,cl,rfl,b,h⟩

end Cost.Syntax.Parse
