import Index.Limit.Generator
import Index.Common
import Index.Tables

/-! Effective common witnesses on negative instances of separation.
The returned family makes the degree, coefficients and graph bounds
available before the user chooses the state budget. -/
namespace Index
open Limit Factor

structure Witnesses (l : Nat) where
  control : Nat
  q : Nat
  s : Nat
  c : Nat
  b : Nat
  get : (n : Nat) → Generator l control b (s * ((q*n+1)^c * 2))

namespace Table
variable {l : Nat} (X Y : Table l) (a w : Nat)

def refutes (F : Witnesses l) : Prop :=
  ∀ n : Nat, let g := F.get n
    X.accepts g.tree ∧
    (Generator.vertices F.control F.b (F.s * ((F.q*n+1)^F.c * 2))).elems.length =
      F.control * (F.s * ((F.q*n+1)^F.c * 2) + 1)^F.b ∧
    Graph.PathBags g.edge ((2*F.b+1)*F.control) ∧
    Graph.CycleRankLE g.edge ((F.b+1)*F.control) ∧
    ∀ B : Table l, B.states ≤ n → B.inside a w →
      (∀ u, B.accepts u → ¬Y.accepts u) → ¬B.accepts g.tree

structure Result (Z : Option (Witnesses l)) : Prop where
  none_iff : Z = none ↔ ∃ B, separates B X Y a w
  sound : ∀ F, Z = some F → X.refutes Y a w F

private def onFailure (ok : Bool) (fn : ok = false → Witnesses l) : Option (Witnesses l) :=
  if neg : ok = false then some (fn neg) else none

private theorem onFailure_spec {ok : Bool} {fn : ok = false → Witnesses l}
    (correct : ok = true ↔ ∃ B, separates B X Y a w)
    (good : ∀ h, X.refutes Y a w (fn h)) :
    X.Result Y a w (onFailure ok fn) := by
  cases ok with
  | false =>
    refine ⟨?_,?_⟩
    · simpa [onFailure] using correct
    · intro F eq
      have e : fn rfl = F := Option.some.inj eq
      exact e ▸ good rfl
  | true =>
    exact ⟨⟨fun _ => correct.mp rfl,fun _ => rfl⟩,fun F h => by simp [onFailure] at h⟩

private def source (D : Complement) (Y : Table l) (a w : Nat) :=
  rootCost Sharp.words.adapt ((D.build Y.read).game a w) (D.start Y.read)

private def pack (D : Complement) (family : Family (source D Y a w) X.read) : Witnesses l :=
  let A := D.build Y.read
  let G := A.game a w
  let W := Word.tester G (0 : Fin (Cost.size G))
  ⟨family.control,A.states,W.states.elems.length,W.counters.elems.length,
      (source D Y a w).tabulate.counters,fun n => family.get (required G (A.states*n))⟩

private theorem pack_spec (D : Complement) (F : Family (source D Y a w) X.read) :
    X.refutes Y a w (pack X Y a w D F) := by
  let A := D.build Y.read
  let G := A.game a w
  let p := D.start Y.read
  intro n
  dsimp only [pack]
  let k := required G (A.states*n)
  let g := F.get k
  obtain ⟨xt,big⟩ := F.good k
  refine ⟨(accepts_iff ..).mp xt,Generator.size ..,g.bounds.1,g.bounds.2,?_⟩
  intro B size inside sub hb
  have win := Aut.guide_bound (D.guides Y.read) (D.initial Y.read)
    (B := B.read) (lo := a) (w := w) inside
    (fun u hu => (D.correct Y.read u).mpr (fun hy =>
      sub u ((accepts_iff ..).mp hu) ((accepts_iff ..).mp hy)))
    g.tree ((accepts_iff ..).mpr hb)
  exact misses G p g.tree (A.states*n) big (win.mono (Nat.mul_le_mul_left _ size))

private def make (D : Complement) : Option (Witnesses l) :=
  let S := source D Y a w
  onFailure (trees.adapt.test S (guard X.read)) fun neg =>
    pack X Y a w D (witnesses S X.read neg)

private theorem make_spec (D : Complement) :
    X.Result Y a w (X.make Y a w D) := by
  let A := D.build Y.read
  let G := A.game a w
  let p := D.start Y.read
  let S := rootCost Sharp.words.adapt G p
  have yes : trees.adapt.test S (guard X.read) = true ↔ ∃ B, separates B X Y a w :=
    ((bounded_iff Sharp.words.adapt trees.adapt G p X.read).trans
      (D.reduction X.read Y.read a w).symm).trans (X.sep_exists Y a w)
  unfold make
  apply onFailure_spec _ _ _ _ yes
  exact fun neg => pack_spec X Y a w D (witnesses S X.read neg)

@[irreducible] def refutations : Option (Witnesses l) := X.make Y a w guidableComplement

theorem refutations_spec :
    X.Result Y a w (X.refutations Y a w) := by
  rw [refutations]
  exact make_spec X Y a w guidableComplement

end Table
end Index
