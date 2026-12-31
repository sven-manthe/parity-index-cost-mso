import Cost.ProjectionDomainCode

/-! Compile each fixed cutoff test on arbitrary numerical safety inputs.
The finite complement at that cutoff is used as a constant table. -/
namespace Cost.Projection.DomainCode
open Index Index.Limit Pilot Pilot.Tree.Joint Effective
open Cost.Machine

private theorem lookupColumn {Y : Type 1} {e : Y → Store} {n : Nat}
    {f i : Y → Nat} (a : Builds e n f) (b : Builds e n i) :
    Builds e n (fun y => priority (f y) (i y)) :=
  ((a.drop b).head).pred

private theorem minimum {Y : Type 1} {e : Y → Store} {n : Nat}
    {f g : Y → Nat} (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun y => min (f y) (g y)) :=
  (a.sub (a.sub b)).congr (by intro; omega)

theorem checked {l : Nat} {z : Root → Nat} (number : Builds env 1 z)
    {Y : Type 1} {e : Y → Store} {n : Nat} (x : Y → Root) (h : Access env 1 e n x)
    (a : Y → Fin l)
    (q u v : ∀ y, Fin (priority (z (x y)) 0 + 1))
    (ha : Builds e n (fun y => (a y).val)) (hq : Builds e n (fun y => (q y).val))
    (hu : Builds e n (fun y => (u y).val)) (hv : Builds e n (fun y => (v y).val)) :
    Tests e n (fun y => (decode l (z (x y))).aut.delta (a y) (q y) (u y) (v y)) := by
  let c := h number
  let extra := lookupColumn c (constant 0)
  let check := lookupColumn (lookupColumn (lookupColumn c (constant 2)) hq) ha
  let next := lookupColumn (lookupColumn (lookupColumn c (constant 3)) hq) ha
  let left := minimum (lookupColumn next (constant 0)) extra
  let right := minimum (lookupColumn next (constant 1)) extra
  apply ((check.equal (constant 1)).both ((hu.equal left).both (hv.equal right))).congr
  intro y
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [decode,unpackWith,Table.aut,Bool.and_eq_true,decide_eq_true_eq,bounded]
  rw [beq_iff_eq]
  exact and_congr Iff.rfl (and_congr
    (Fin.val_inj (a := u y) (b := bounded (priority (z (x y)) 0)
      (priority (priority (priority (priority (z (x y)) 3) (q y).val) (a y).val) 0)))
    (Fin.val_inj (a := v y) (b := bounded (priority (z (x y)) 0)
      (priority (priority (priority (priority (z (x y)) 3) (q y).val) (a y).val) 1))))

theorem decode_dim {z : Root → Nat} (number : Builds env 1 z) {l : Nat} :
    Builds env 1 (fun x => (decode l (z x)).aut.states) :=
  (lookupColumn number (constant 0)).succ

theorem decode_initial {z : Root → Nat} (number : Builds env 1 z) {l : Nat} :
    Builds env 1 (fun x => vec fun q => ((decode l (z x)).aut.initial q).toNat) := by
  apply vector (decode_dim number)
  intro Y e n x h q hq
  have d := minimum (lookupColumn (h number) (constant 1)) (lookupColumn (h number) (constant 0))
  apply (hq.equal d).congr
  intro y
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [decode,unpackWith,Table.aut,decide_eq_true_eq,bounded]
  exact Fin.val_inj (a := q y) (b := bounded (priority (z (x y)) 0) (priority (z (x y)) 1))

private theorem decode_delta {z : Root → Nat} (number : Builds env 1 z) {l : Nat} :
    Builds env 1 (fun x => vec fun a => vec fun q => vec fun u => vec fun v =>
      ((decode l (z x)).aut.delta a q u v).toNat) :=
  vectors4 (constant l) (decode_dim number) _ (checked number)

theorem fixed_right_build {l : Nat} (S : STree l) :
    Builds env 1 (fun x => code ⟨l,S.tabulate,guard (decode l x.down).aut⟩) := by
  have dim := decode_dim (l := l) input
  apply guard_code_build S _ dim (decode_initial input) (decode_delta input)
  apply vector dim
  intro _ _ _ _ _ _ _
  exact constant 0

/-- Replace a fixed or varying B component by a decoded safety domain.
Only the supplied S columns are reused. All guard columns are generated
from the numerical domain code. -/
theorem replace_guard {l : Nat} (S : Root → STree l) (B : Root → BTree l)
    {z : Root → Nat} (number : Builds env 1 z)
    (build : Builds env 1 (fun x => code ⟨l,(S x).tabulate,B x⟩)) :
    Builds env 1 (fun x => code ⟨l,(S x).tabulate,guard (decode l (z x)).aut⟩) := by
  have dim := decode_dim (l := l) number
  have columnFromInput (i : Nat) (hi : i < 15) :
      Builds env 1 (fun x => column ⟨l,(S x).tabulate,B x⟩ i) := by
    apply (lookupColumn build (constant i)).congr
    intro x
    unfold Tree.Joint.code
    rw [priority_eq _ _ (by simpa)]
    simp [List.getElem_range]
  apply assemble
  intro i hi
  match i with
  | 0 => exact constant l
  | 1 | 2 | 3 | 6 | 8 | 10 | 11 | 13 => exact columnFromInput _ hi
  | 4 => exact dim
  | 5 => exact constant 0
  | 7 => exact decode_initial number
  | 9 => exact decode_delta number
  | 12 =>
    apply vector dim
    intro _ _ _ _ _ _ _
    exact constant 0
  | 14 =>
    apply vectors4 (constant l) dim
    intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact constant (dir (fun _ => 0))
  | _+15 => omega

theorem fixed_right_test {l : Nat} (S : STree l) :
    DecidableProblem (fun z => trees.adapt.test S (guard (decode l z).aut) = true) := by
  classical
  let inst (x : Root) : Tree.Joint.Instance := ⟨l,S.tabulate,guard (decode l x.down).aut⟩
  have run := solve inst (fixed_right_build S)
  have built : Builds (fun x : Nat => fun _ => x) 1
      (fun z =>
        let Q := trees.adapt.test S (guard (decode l z).aut) = true
        (@decide Q (Classical.propDecidable Q)).toNat) := by
    apply (run.pull (d := fun x : Nat => fun _ => x) (m := 1) (fun x => (⟨x⟩ : Root))
      (Nat.le_refl _) (by intro _ _ _; rfl)).congr
    intro z
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    let Q := trees.adapt.test S (guard (decode l z).aut) = true
    change Q ↔ @decide Q (Classical.propDecidable _) = true
    exact (@decide_eq_true_iff Q (Classical.propDecidable _)).symm
  exact built.machine

theorem fixed_right_decides {l : Nat} (Y : Aut l) :
    DecidableProblem (fun z => subsetTest guidableComplement trees.adapt (decode l z).aut Y = true) :=
  fixed_right_test ((guidableComplement.build Y).free)

theorem fixed_cap_decides {l w : Nat} (F : Source l w) (k : Nat) :
    DecidableProblem (fun z => F.boundTest (decode l z).aut k = true) :=
  fixed_right_decides (F.capAut k)

/-- Compiling the right-hand table uniformly in the cutoff suffices
for an arithmetic stage test on all numerical safety domains. -/
theorem uniform_test {l : Nat} (S : Nat → STree l) (B : Nat → BTree l)
    (build : Builds env 1 (fun x => code ⟨l,(S x.down).tabulate,B x.down⟩)) :
    Decides (fun z _ k => trees.adapt.test (S k) (guard (decode l z).aut) = true) := by
  classical
  let inst (x : Root) : Tree.Joint.Instance :=
    ⟨l,(S (tail x.down)).tabulate,guard (decode l (head x.down)).aut⟩
  have indexed := replace_guard (fun x => S (tail x.down)) (fun x => B (tail x.down))
    input.head (unary_comp input.tail build)
  have run := solve inst indexed
  have first : Builds Sim.testEnv 3 (fun x => x.1) :=
    (proj (i := 0) (by decide)).congr (by intro; rfl)
  have third : Builds Sim.testEnv 3 (fun x => x.2.2) :=
    (proj (i := 2) (by decide)).congr (by intro; rfl)
  apply Builds.machine
  apply (unary_comp (first.pair third) run).congr
  intro x
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  let Q := trees.adapt.test (S x.2.2) (guard (decode l x.1).aut) = true
  have same : (fun x => trees.test (inst x).T (inst x).B) ⟨pair x.1 x.2.2⟩ = true ↔ Q := by
    simp [inst,Q,head,tail,select_pair,Index.TreeAlgorithm.adapt]
  exact same.trans (@decide_eq_true_iff Q (Classical.propDecidable _)).symm

/-- Alternative sufficient condition. The right-hand complement table varies
with the cutoff. The safety-input parsing, inclusion solver, and
arithmetic stage quantifier are already uniform. See PilotProjection for an unconditional proof. -/
theorem sigma_of_uniform_tables (p : List Pilot.Op) (m : Nat)
    (build :
      let F := exampleSource p m
      Builds env 1 (fun x =>
        let S := (guidableComplement.build (F.capAut x.down)).free
        code ⟨_,S.tabulate,guard (decode _ 0).aut⟩)) :
    SigmaOne (problem p m) := by
  let F := exampleSource p m
  let S k := (guidableComplement.build (F.capAut k)).free
  have dec : Decides (fun z _ k => F.boundTest (decode _ z).aut k = true) :=
    uniform_test S (fun _ => guard (decode _ 0).aut) build
  refine ⟨_,dec,fun z => ?_⟩
  unfold problem
  exact exists_congr fun k => (F.boundTest_iff _ _).symm

end Cost.Projection.DomainCode
