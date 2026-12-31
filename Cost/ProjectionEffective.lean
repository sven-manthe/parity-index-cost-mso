import Cost.ProjectionEffectiveSafety

/-! Compile the finite boundedness test for the unary safety family
into the same machine model as the hardness reduction. -/
namespace Cost.Projection.Effective
open Index Index.Limit Pilot Pilot.Games Pilot.Tree.Joint
open Cost.Machine Cost.Machine.Shape

variable {Y : Type 1} {e : Y → Store} {n : Nat}

theorem finite_switch {l : Nat} (a : Y → Fin l)
    (ha : Builds e n (fun y => (a y).val)) (f : Fin l → Y → Nat)
    (run : ∀ i, Builds e n (f i)) :
    Builds e n (fun y => f (a y) y) := by
  let value (ps : List (Fin l)) y :=
    ps.foldr (fun i z => if a y = i then f i y else z) 0
  have compute (ps : List (Fin l)) : Builds e n (value ps) := by
    induction ps with
    | nil => exact constant 0
    | cons i ps ih =>
      let eq := ha.equal (constant i.val)
      apply ((eq.mul (run i)).add (eq.neg.mul ih)).congr
      intro y
      by_cases same : a y = i
      · simp [value,same]
      · have diff : (a y).val ≠ i.val := fun h => same (Fin.ext h)
        simp [value,same,diff]
  apply (compute (List.finRange l)).congr
  intro y
  have read (ps : List (Fin l)) (h : a y ∈ ps) : value ps y = f (a y) y := by
    induction ps with
    | nil => cases h
    | cons i ps ih =>
      by_cases same : a y = i
      · simp [value,same]
      · have inTail := (List.mem_cons.mp h).resolve_left same
        simpa [value,same] using ih inTail
  exact read _ (List.mem_finRange _)

theorem vectors4 {a b : Root → Nat}
    (la : Builds env 1 a) (lb : Builds env 1 b)
    (f : ∀ x, Fin (a x) → Fin (b x) → Fin (b x) → Fin (b x) → Nat)
    (run : ∀ {Y : Type 1} {e : Y → Store} {n} (p : Y → Root), Access env 1 e n p →
      ∀ (i : ∀ y, Fin (a (p y))) (j q r : ∀ y, Fin (b (p y))),
      Builds e n (fun y => (i y).val) → Builds e n (fun y => (j y).val) →
      Builds e n (fun y => (q y).val) → Builds e n (fun y => (r y).val) →
      Builds e n (fun y => f (p y) (i y) (j y) (q y) (r y))) :
    Builds env 1 (fun x => vec fun i => vec fun j => vec fun q => vec fun r => f x i j q r) := by
  apply vector la
  intro _ _ _ p hp _ hi
  apply vector (hp lb)
  intro _ _ _ q hq _ hj
  apply vector (hq (hp lb))
  intro _ _ _ r hr _ hq'
  apply vector (hr (hq (hp lb)))
  intro _ _ _ s hs _ hr'
  exact run _ (hp.comp (hq.comp (hr.comp hs))) _ _ _ _
    (hs (hr (hq hi))) (hs (hr hj)) (hs hq') hr'

theorem assemble (g : Root → Tree.Joint.Instance)
    (h : ∀ i, i < 15 → Builds env 1 (fun x => column (g x) i)) :
    Builds env 1 (fun x => code (g x)) := by
  suffices ∀ xs : List Nat, (∀ i ∈ xs, i < 15) →
      Builds env 1 (fun x => pack (xs.map (column (g x)))) from
    this (List.range 15) (by simp)
  intro xs
  induction xs with
  | nil => exact fun _ => constant 0
  | cons i xs ih =>
    intro bound
    exact (h i (bound i (by simp))).succ.pair (ih fun j mem => bound j (by simp [mem]))


theorem guard_code_build {l : Nat} (S : STree l) (A : Root → Aut l)
    (dim : Builds env 1 (fun x => (A x).states))
    (initial : Builds env 1 (fun x => vec fun q => ((A x).initial q).toNat))
    (delta : Builds env 1 (fun x => vec fun a => vec fun q => vec fun l => vec fun r =>
      ((A x).delta a q l r).toNat))
    (priorities : Builds env 1 (fun x => vec (A x).priority)) :
    Builds env 1 (fun x => code ⟨l,S.tabulate,guard (A x)⟩) := by
  apply assemble
  intro i hi
  match i with
  | 0 => exact constant l
  | 1 => exact constant S.tabulate.states
  | 2 => exact constant S.tabulate.moves
  | 3 => exact constant S.tabulate.counters
  | 4 => exact dim
  | 5 => exact constant 0
  | 6 => exact constant S.tabulate.start.val
  | 7 => exact initial
  | 8 => exact constant (vec fun q => vec fun a => vec fun m => dir fun r => (S.tabulate.legal q a m r).toNat)
  | 9 => exact delta
  | 10 => exact constant (vec fun q => vec fun a => vec fun m => dir fun r => (S.tabulate.next q a m r).val)
  | 11 => exact constant (vec fun q => vec fun a => vec fun m => dir fun r => S.tabulate.priority q a m r)
  | 12 => exact priorities
  | 13 => exact constant (vec fun q => vec fun a => vec fun m => dir fun r => vec fun c =>
      Pilot.Tree.sName (S.tabulate.action q a m r c))
  | 14 =>
    apply vectors4 (constant l) dim
    intro _ _ _ _ _ _ _ _ _ _ _ _ _
    exact constant (dir (fun _ => 0))
  | _+15 => omega

section Automata
variable {α : Type} (symbols : Listing α) (A : Root → Safety α)
variable (C : SafetyCode A)

abbrev codeWith (S : STree (alphabet symbols).elems.length) (x : Root) : Tree.Joint.Instance :=
  ⟨_,S.tabulate,guard (safetyAut symbols (A x))⟩

private local instance stateEq (x : Root) : DecidableEq (A x).S := (A x).eq

include C in
private theorem delta_build
    {Y : Type 1} {e : Y → Store} {n} (x : Y → Root) (h : Access env 1 e n x)
    (a : Y → Fin (alphabet symbols).elems.length)
    (q l r : ∀ y, Fin (safetyAut symbols (A (x y))).states)
    (ha : Builds e n (fun y => (a y).val))
    (hq : Builds e n (fun y => (q y).val))
    (hl : Builds e n (fun y => (l y).val))
    (hr : Builds e n (fun y => (r y).val)) :
    Tests e n (fun y => (safetyAut symbols (A (x y))).delta (a y) (q y) (l y) (r y)) := by
  let decoded y := (A (x y)).states.read (q y)
  have readState : Builds e n (fun y => C.name (x y) (decoded y)) :=
    vectorRead (C.present.lift h) hq
  apply finite_switch a ha
    (fun j y => ((safetyAut symbols (A (x y))).delta j (q y) (l y) (r y)).toNat)
  intro j
  let sym := (alphabet symbols).read j
  have check := C.check x h sym decoded readState
  have left := (C.present.lift h).index (C.next x h sym false decoded readState)
  have right := (C.present.lift h).index (C.next x h sym true decoded readState)
  refine (check.both ((hl.equal left).both (hr.equal right))).congr ?_
  intro y
  change ( (A (x y)).check (decoded y) sym &&
    (decide ((l y).val = (number (A (x y)).states ((A (x y)).next (decoded y) sym false))) &&
     decide ((r y).val = (number (A (x y)).states ((A (x y)).next (decoded y) sym true))))).toNat = _
  unfold safetyAut
  simp only [number,Fin.ext_iff,decoded,sym]
  congr 2

include C in
private theorem initial_build
    {Y : Type 1} {e : Y → Store} {n} (x : Y → Root) (h : Access env 1 e n x)
    (q : ∀ y, Fin (safetyAut symbols (A (x y))).states)
    (hq : Builds e n (fun y => (q y).val)) :
    Tests e n (fun y => (safetyAut symbols (A (x y))).initial (q y)) := by
  have ini := (C.present.index C.init)
  exact (hq.equal (h ini)).congr (by
    intro y
    change (decide ((q y).val = ((A (x y)).states.code (A (x y)).init).val)).toNat =
      (decide (q y = (A (x y)).states.code (A (x y)).init)).toNat
    simp [Fin.ext_iff])

include C in
theorem code_build (S : STree (alphabet symbols).elems.length) :
    Builds env 1 (fun x => code (codeWith symbols A S x)) := by
  let l := (alphabet symbols).elems.length
  have dim : Builds env 1 (fun x => (safetyAut symbols (A x)).states) :=
    Games.size C.present.lst
  apply guard_code_build S _ dim
  · exact vector dim (initial_build symbols A C)
  · exact vectors4 (constant l) dim _ (delta_build symbols A C)
  · apply vector dim
    intro _ _ _ _ _ _ _
    exact constant 0

end Automata

variable (p : List Pilot.Op) (m : Nat)

abbrev codeFor (S : STree (alphabet (TM.alphabet p m)).elems.length) (x : Root) : Tree.Joint.Instance :=
  ⟨_,S.tabulate,guard (singlesAut p m x.down)⟩

theorem family_code (S : STree (alphabet (TM.alphabet p m)).elems.length) :
    Builds env 1 (fun x => code (codeFor p m S x)) :=
  code_build (TM.alphabet p m) (fun x => safety (singlesScans p m x.down)) (SafetyCode.singles p m) S

/-- The domination algorithm on the fixed family of safety domains
is a Pilot computation, even for an arbitrary fixed S machine. -/
theorem effective_test (S : STree (alphabet (TM.alphabet p m)).elems.length) :
    DecidableProblem (boundedTest S) := by
  classical
  have build := solve (codeFor p m S) (family_code p m S)
  have result : Builds (fun x : Nat => fun _ => x) 1
      (fun x => (decide (boundedTest S x)).toNat) := by
    apply (build.pull (fun x : Nat => (⟨x⟩ : Root)) (Nat.le_refl _) (fun _ _ _ => rfl)).congr
    intro x
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    change boundedTest S x ↔ @decide (boundedTest S x) (Classical.propDecidable _) = true
    exact (@decide_eq_true_iff (boundedTest S x) (Classical.propDecidable _)).symm
  exact result.machine

end Cost.Projection.Effective

namespace Cost.Projection
open Index Index.Limit Cost.Machine Cost.Machine.Shape

/-- An executable one-set projection with finite values at every pair.
Boundedness on the displayed unary safety family is Σ₁-complete,
and no S tree automaton represents its projection on regular inputs. -/
theorem one_set_example_exact :
    ∃ (p : List Pilot.Op) (m : Nat),
      Complete SigmaOne (projectedProblem (rowExample p m)) ∧
      (∀ t X, ∃ k, (exampleSource p m).cap t X k) ∧
      (∀ S : STree (alphabet (TM.alphabet p m)).elems.length,
        ¬ Representative (exampleSource p m) S) := by
  obtain ⟨p,m,hard,finite,obstruction⟩ := one_set_example
  exact ⟨p,m,hard,finite,fun S => obstruction S (Effective.effective_test p m S)⟩

end Cost.Projection
