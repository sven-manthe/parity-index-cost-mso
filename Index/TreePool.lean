import Index.FreshPath
import Index.Optimized
import Index.Occurrence

/-! Run the selector once over the entire input tree. At each address
a slot is meaningful only in the local pool. Packing the lower private
label with the slot requires no globally persistent record identity. -/
namespace Index.Selection
open Factor.Optimized Classical
noncomputable section

abbrev Addr := List Bool

structure Layout {α : Type} (A : Arena α) (w : Nat) where
  allowed : Addr → Batch α
  bound : ∀ x, A.state x < w
  finite : ∀ a (p : Pool α), Arena.covered (fun x => p x > 0) →
    Arena.covered (fun y => allowed a y ∧ ∀ x, A.parent y = some x → p x > 0)

namespace Layout
variable {α : Type} {A : Arena α} {w m : Nat} (L : Layout A w)

def batch (a : Addr) (p : Pool α) : Batch α :=
  fun y => L.allowed a y ∧ ∀ x, A.parent y = some x → p x > 0

def beforeRev : Addr → Pool α
  | [] => fun _ => 0
  | _::s => (A.selector w (beforeRev s) (L.batch s.reverse (beforeRev s))).pool

def prev (a : Addr) := L.beforeRev a.reverse
def inputs (a : Addr) := L.batch a (L.prev a)
def plan (a : Addr) := A.selector w (L.prev a) (L.inputs a)
def pool (a : Addr) := (L.plan a).pool

theorem prev_child (a : Addr) (d : Bool) : L.prev (a++[d]) = L.pool a := by
  simp [prev,List.reverse_append,beforeRev,pool,plan,inputs]

theorem width (a : Addr) : A.width (L.inputs a) w :=
  ⟨List.range w,by simp,fun x _ => List.mem_range.mpr (L.bound x)⟩

theorem good (a : Addr) : A.Good (L.inputs a) (2^w-1) (2*w*A.h) (L.plan a) :=
  (A.selector_spec w).1 _ _ (L.width a)

theorem covered (a : Addr) : Arena.covered (L.inputs a) := by
  apply L.finite
  unfold prev
  generalize a.reverse = s
  induction s with
  | nil => exact ⟨[],fun _ hx => (Nat.lt_irrefl 0 hx).elim⟩
  | cons d s ih =>
    have H := L.finite s.reverse _ ih
    apply H.sub
    intro x hx
    have eq : L.prev s.reverse = L.beforeRev s := by simp [prev]
    have sel := (L.good s.reverse).selected
    unfold plan inputs at sel
    rw [eq] at sel
    exact sel x hx

theorem allowed_of {x : α} {a : Addr} (hx : L.pool a x > 0) : L.allowed a x :=
  ((L.good a).selected _ hx).1

def pack {a : Addr} {x : α} (hx : L.pool a x > 0) (i : Fin m) :
    Fin (slots w*m) :=
  let u := key (2^w-1) (A.state x) (L.pool a x - 1)
  have cap : L.pool a x ≤ 2^w-1 := (L.good a).cap x
  have lt : u < slots w := by
    simpa [key,slots,u] using key_lt (s := 0)
      (show L.pool a x - 1 < 2^w-1 by omega) (L.bound x)
  ⟨key m u i.val,by simpa [key] using key_lt (s := 0) i.isLt lt⟩

theorem pack_inj {a : Addr} {x y : α} (hx : L.pool a x > 0) (hy : L.pool a y > 0)
    {i j : Fin m} (eq : L.pack hx i = L.pack hy j) : x = y ∧ i = j := by
  have inner := (key_eq i.isLt j.isLt).mp (congrArg Fin.val eq)
  have cx : L.pool a x ≤ 2^w-1 := (L.good a).cap x
  have cy : L.pool a y ≤ 2^w-1 := (L.good a).cap y
  have names := (key_eq (show L.pool a x - 1 < 2^w-1 by omega)
    (show L.pool a y - 1 < 2^w-1 by omega)).mp inner.1
  have same : L.pool a x = L.pool a y := by omega
  exact ⟨(L.good a).unique x y hx same names.1,Fin.ext inner.2⟩

def unpack (a : Addr) (k : Fin (slots w*m)) (fallback : α × Fin m) : α × Fin m :=
  if h : ∃ q : α × Fin m, ∃ l : L.pool a q.1 > 0, L.pack l q.2 = k
  then choose h else fallback

theorem decode {a : Addr} {x : α} (hx : L.pool a x > 0) (i : Fin m) (q : α × Fin m) :
    L.unpack a (L.pack hx i) q = (x,i) := by
  unfold unpack
  split
  next h =>
    obtain ⟨l,e⟩ := choose_spec h
    exact Prod.ext (L.pack_inj l hx e).1 (L.pack_inj l hx e).2
  next h => exact (h ⟨(x,i),hx,rfl⟩).elim

end Layout
end
end Index.Selection
