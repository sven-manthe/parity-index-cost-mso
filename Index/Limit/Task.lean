import Index.FiniteTrees
import Index.Limit.Arena

/-! A joint tree witness for two cost objectives. All branching
choices are made after the whole move has been fixed. -/
namespace Index.Limit
open Factor

structure Task where
  V : Type
  U : Type
  vertices : Listing V
  moves : Listing U
  eq : DecidableEq V
  eqU : DecidableEq U
  ns : Nat
  nb : Nat
  initial : V → Bool
  legal : V → U → Bool
  next : V → U → Bool → V
  sp : V → U → Bool → Nat
  bp : V → U → Bool → Nat
  sop : V → U → Bool → Fin ns → SOp
  bop : V → U → Bool → Fin nb → BOp

namespace Task
variable (F : Task)

def Pass (v : Nat → F.V) (u : Nat → F.U) (d : Nat → Bool) (b k : Nat) :=
  MaxEven (fun i => F.sp (v i) (u i) (d i)) ∧
  MaxEven (fun i => F.bp (v i) (u i) (d i)) ∧
  (∀ c n, F.sop (v n) (u n) (d n) c = .checkReset →
    k < sCount (fun i => F.sop (v i) (u i) (d i) c) n) ∧
  (∀ c n, bCount (fun i => F.bop (v i) (u i) (d i) c) n ≤ b)

def Realizes (x : F.V) (b k : Nat) (v : Addr → F.V) (u : Addr → F.U) :=
  v [] = x ∧
    (∀ a, F.legal (v a) (u a) = true) ∧
    (∀ a d, v (a++[d]) = F.next (v a) (u a) d) ∧
    ∀ δ : Word.Ray, F.Pass (fun i => v (Odd.pref δ i)) (fun i => u (Odd.pref δ i)) δ b k

def Witness (x : F.V) (b k : Nat) :=
  ∃ v u, F.Realizes x b k v u

def unbounded := ∃ b, ∀ k, ∃ x, F.initial x ∧ F.Witness x b k

end Task
end Index.Limit
