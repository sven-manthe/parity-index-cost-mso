import Index.Limit.Decide
import Index.Sharp.Word

/-! Numerical bounds for the concrete domination and word algorithms.
No winning strategy, counter valuation, or accepting run is an argument
of the bounds. -/
namespace Index

namespace Listing
variable {X Y : Type}

theorem prod_len (xs : Listing X) (ys : Listing Y) :
    (xs.prod ys).elems.length = xs.elems.length * ys.elems.length := by
  simp [prod,List.length_flatMap,List.map_const',List.sum_replicate_nat]

theorem arr_len (n : Nat) (xs : Listing X) :
    (arr n xs).elems.length = xs.elems.length ^ n := by
  change (Enumeration.functions xs.elems n).length = _
  induction n with
  | zero => simp [Enumeration.functions]
  | succ n ih =>
    simp [Enumeration.functions,List.length_flatMap,List.map_const',
      List.sum_replicate_nat,ih,Nat.pow_succ]

theorem func_len [DecidableEq X] (xs : Listing X) (ys : Listing Y) :
    (xs.func ys).elems.length = ys.elems.length ^ xs.elems.length := by
  simp only [func,List.length_map,arr_len]

theorem fin_len (n : Nat) : (fin n).elems.length = n := by simp [fin]
theorem bool_len : Listing.bool.elems.length = 2 := rfl

end Listing

namespace Limit
open Listing

def memory (e : Nat) := (2^e)^(2^e) * 2^e

theorem memory_eq (F : Arena) :
    (Monitor.states F).elems.length = memory (Monitor.symbols F).elems.length := by
  simp only [Monitor.states,Monitor.masks,prod_len,func_len,memory]
  rfl

/-- Compute the product size without listing the masks or monitor. -/
def cutoff (F : Task) :=
  let v := F.vertices.elems.length * 2^F.ns
  let e := v * (F.moves.elems.length * (2 * 2^F.ns))
  memory e * v

theorem cutoff_eq (F : Task) : cutoff F =
    memory (Monitor.symbols F.arena).elems.length * F.vertices'.elems.length := by
  simp only [cutoff,Monitor.symbols,Task.arena,Task.vertices',Task.replies,prod_len,
    arr_len,bool_len]

/-- Uniform over all initial vertices. At B cap zero there is only one
valuation, even if the right-hand machine has counters. -/
theorem no_witness (F : Task) (neg : F.test solver = false)
    (x : F.V) (init : F.initial x) : ¬ F.Witness x 0 (cutoff F) := by
  have loss : Monitor.test F.arena (F.beginAt x) = false := by
    apply Bool.eq_false_iff.mpr
    intro win
    have pos : F.test solver = true :=
      List.any_eq_true.mpr ⟨x,F.vertices.covers _,Bool.and_eq_true_iff.mpr ⟨init,win⟩⟩
    simp [neg] at pos
  obtain ⟨H,size⟩ := Monitor.no_size F.arena _ loss
  apply Task.of_adam H
  simp only [Task.Defense.cap,Task.Defense.cells,prod_len,arr_len,size,memory_eq,cutoff_eq]
  have one : (Listing.fin (0+1)).elems.length = 1 := rfl
  rw [one,Nat.one_pow,Nat.mul_one]
  exact Nat.le_refl _

variable {l : Nat}
def treeThreshold (S : STree l) (X : Aut l) :=
  cutoff (joint S.tabulate (guard X))

theorem tree_bound (S : STree l) (X : Aut l)
    (yes : trees.adapt.test S (guard X) = true) (t : InputTree l) (hx : X.accepts t) :
    ¬ S.high t (treeThreshold S X) := by
  intro hi
  obtain ⟨x,ini,w⟩ := Joint.combine S.tabulate (guard X) t 0 _
    ((guard_iff X t 0).mpr hx) ((S.tabulate_iff t _).mpr hi)
  apply no_witness _ _ x ini w
  exact (Bool.not_eq_true' _).mp yes

end Limit

namespace Sharp

/-- The factor accumulated in one complete layer of the cascade. -/
def factor (m k : Nat) := (k+4)^(m*(m+1)) + 1

theorem span_eq (k h w : Nat) : spanBound k h w = (k+4)^w * h := by
  induction w with
  | zero => simp [spanBound]
  | succ w ih =>
    rw [spanBound,Nat.pow_succ',Nat.mul_assoc,← ih]
    generalize spanBound k h w = t
    dsimp only
    rw [Nat.add_mul,Nat.add_mul]
    omega

variable {X : Type} (A : Alg X)

theorem budget_eq (k r h : Nat) :
    Engine.budget A k r h + h = (factor A.elts.elems.length k)^r * h := by
  induction r generalizing h with
  | zero => simp [Engine.budget]
  | succ r ih =>
    rw [Engine.budget,Nat.add_assoc,← Engine.emitBound,ih,Nat.pow_succ,Nat.mul_assoc]
    simp only [Engine.emitBound,uniformBound,span_eq,factor,Nat.add_mul,Nat.one_mul]

def threshold (m k : Nat) := 3 * ((factor m k)^m - 1)

theorem threshold_eq {l : Nat} {T : WordTable l} (N : Model T) (k : Nat) :
    N.threshold k = threshold N.alg.elts.elems.length k := by
  rw [Model.threshold,threshold,← Nat.mul_one ((factor _ _) ^ _),← budget_eq]
  simp

/-- Matrix count from the input table, without enumerating matrices. -/
def matrixCount {l : Nat} (T : WordTable l) :=
  2 ^ (T.states * ((B.top T + 1) * 3 ^ T.counters) * T.states)

theorem matrixCount_eq {l : Nat} (T : WordTable l) :
    matrixCount T = (model T).alg.elts.elems.length := by
  change _ = (B.mats T).elems.length
  simp only [matrixCount,B.mats,B.labs,List.length_map,Listing.prod_len,
    Listing.arr_len,Listing.func_len,Listing.fin_len,Listing.bool_len,← Nat.pow_mul]

open Factor
variable {Y : Type} [DecidableEq Y] (xs : Listing Y) (B : BWord Y)

def wordThreshold (k : Nat) :=
  threshold (matrixCount (B.tabulate xs)) k

theorem word_bound (k : Nat) :
    ∃ σ : List Y → Y → (words.adapt.convert xs B).Out, ∀ s,
      ¬ B.low s (wordThreshold xs B k) →
      (words.adapt.convert xs B).high s (fun i => σ (Odd.pref s i) (s i)) k := by
  rw [wordThreshold,matrixCount_eq]
  let T := B.tabulate xs
  let N := model T
  refine ⟨fun a x => N.machine.resolver k (a.map xs.code) (xs.code x),?_⟩
  intro s hi
  apply (SWord.preimage_high N.machine.toWord xs.code s _ k).mpr
  have large : ¬ T.machine.low (fun i => xs.code (s i)) (N.threshold k) := by
    rw [threshold_eq]
    simpa only [T,BWord.tabulate_low,Listing.read_code] using hi
  simpa only [Odd.pref,List.map_map,Function.comp_def] using N.resolve k _ large

end Sharp
end Index
