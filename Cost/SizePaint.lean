import Cost.SizePaintCounts
import Cost.SizeRegSyntax

/-! A uniform bound on the state and color requirements of the concrete
clause verifier. The bound follows its local tests, finite conjunctions
and label projections. -/
namespace Cost.Size
open Index Index.Factor Cost.Prefix

def edgeCheckDepth (m q h r : Nat) :=
  4 + (0 + (0 + (0 + (h + (10+4)*r + 4) + 4) + 4) + 4) + 4 + m * (q * 2) + 1

def edgePointDepth (m q h r : Nat) :=
  2 * (1 + edgeCheckDepth m q h r) + 8 + 22

def edgeDepth (m q h r : Nat) :=
  ((((edgePointDepth m q h r + 4) * 2^r + 4) * q + 4) * q + 4) * 2

def certificateDepth (h r : Nat) :=
  0 + (0 + (0 + (0 + (h + (13+4)*(r*5) + 4) + 4) + 4) + 4) + 4

def witnessDepth (m q h r : Nat) := certificateDepth h r + witnessLetters m q r + 1

def coloringDepth (m q h r : Nat) :=
  edgeDepth m q h r + (0+ (0+0+4) +4 + colorStates q r +1) + 4 + profiles q r ^ 2 + 1

def verifierDepth (m q h r : Nat) :=
  coloringDepth m q h r + (0 + (witnessDepth m q h r + 1) + 4) + 4 +
    (profiles q r * profiles q r + 1) + 1

variable {l m r : Nat} (A : Aut m) (view : Fin m → Fin l)
    (lift : Fin l → Fin m) (hit : Fin r → Fin m → Prop) [∀ i, DecidablePred (hit i)]
    (h : Nat) (palette : ∀ q, A.priority q ≤ h)

namespace Edge
open Profile

private theorem score_bound (μ : Mask r) (j : Fin r) :
    Bounded 10 (Prefix.Edge.score A hit μ j) :=
  (Bounded.top _).equiv (Bounded.somewhere _)

include palette

private theorem check_bound (d : Bool) (a b : A.Q) (μ : Mask r) :
    Bounded (edgeCheckDepth m A.states h r) (Prefix.Edge.check A view hit d a b μ) := by
  apply Bounded.weaken
  · unfold Prefix.Edge.check Prefix.Edge.Valid
    have fair := Bounded.fair (d := h) (fun x : Prefix.Edge.Data A =>
      if x.2.2.2 then A.priority x.2.2.1 else 0) (by
        intro x
        split
        · exact palette _
        · exact Nat.zero_le _)
    exact ((Bounded.subtree ..).and ((@Bounded.all _ _ _).and
      ((@Bounded.triple _ _ _).and ((@Bounded.triple _ _ _).and
        (fair.and (Bounded.every _ (score_bound A hit μ) _)))))).ex _
  · simp only [edgeCheckDepth,Listing.fin_len,Listing.prod_len,Listing.bool_len]
    exact Nat.le_refl _

private theorem point_bound (d : Bool) (a b : A.Q) (μ : Mask r) :
    Bounded (edgePointDepth m A.states h r) (Prefix.Edge.atPoint A view hit d a b μ) := by
  unfold Prefix.Edge.atPoint edgePointDepth
  apply Bounded.congr
  apply Bounded.eachPoint
  exact (Bounded.somewhere _).equiv ((check_bound A view hit h palette d a b μ).map _)

private theorem correct_bound :
    Bounded (edgeDepth m A.states h r) (Prefix.Edge.correct A view hit) := by
  apply Bounded.weaken
  · unfold Prefix.Edge.correct
    apply Bounded.congr
    apply Bounded.every
    intro d
    apply Bounded.every
    intro a
    apply Bounded.every
    intro b
    apply Bounded.every
    intro μ
    exact point_bound A view hit h palette d a b μ
  · simp only [edgeDepth,Listing.fin_len,Listing.bool_len,Profile.masks,Listing.arr_len]
    exact Nat.le_refl _

end Edge

private theorem track_bound {L Q : Type} (ls : Listing Q) [DecidableEq Q] (q₀ : Q)
    (next : Q → L → Bool → Q) {P : (Addr → L × Q) → Prop} {d : Nat} {R : Reg P}
    (b : Bounded d R) :
    Bounded (0 + (0+d+4) +4 + ls.elems.length +1) (Reg.track ls q₀ next R) := by
  unfold Reg.track
  apply Bounded.congr
  exact ((Bounded.top _).and ((Bounded.edge _).and b)).ex ls

include palette

private theorem coloring_bound :
    Bounded (coloringDepth m A.states h r) (Coloring.monitor A view lift hit) := by
  apply Bounded.weaken
  · unfold Coloring.monitor
    apply Bounded.congr
    letI : DecidableEq (Coloring.Q A hit) := Coloring.equal A hit
    exact (((Edge.correct_bound A view hit h palette).map _).and
      (track_bound (Coloring.listing A hit) _ _ (@Bounded.all _ _ _))).ex _
  · simp only [coloringDepth,arrows_len,coloring_len]
    exact Nat.le_refl _

set_option maxSynthPendingDepth 128 in
set_option synthInstance.maxSize 4096 in
omit [∀ i, DecidablePred (hit i)] in
private theorem certificate_bound :
    Bounded (certificateDepth h r) (Witness.certificateReg A view lift hit) := by
  letI : DecidablePred (Witness.rootRule (l := l) (A := A) (hit := hit)) := fun x => by
    unfold Witness.rootRule Witness.dir Witness.cone Witness.pin Witness.lane
    infer_instance
  letI (x : Witness.Label (l := l) A hit) (d : Bool) :
      DecidablePred (Witness.edgesRule x d) := fun y => by
    unfold Witness.edgesRule Witness.dir Witness.key Witness.cone Witness.pin Witness.lane
    infer_instance
  letI (x y : Witness.Label (l := l) A hit) : DecidablePred (Witness.runRule x y) :=
    fun z => by unfold Witness.runRule; infer_instance
  letI : DecidablePred (Witness.localRule (A := A) (hit := hit) view lift) := fun x => by
    unfold Witness.localRule Witness.pointRule Witness.evt Witness.marked Witness.source
      Witness.dir Witness.key Witness.cone Witness.pin Witness.lane
    infer_instance
  apply Bounded.weaken
  · unfold Witness.certificateReg
    apply Bounded.congr
    have fair := Bounded.fair (d := h) (fun x : Witness.Label (l := l) A hit =>
      A.priority x.2.2.1) (fun x => palette _)
    have points := Bounded.every _ (fun (ij : Fin r × Fin 5) =>
      Bounded.one (fun x : Witness.Label (l := l) A hit => Witness.pin x ij.1 ij.2))
      ((Listing.fin r).prod (.fin 5))
    exact (@Bounded.top _ _ _).and ((@Bounded.edge _ _ _).and
      ((@Bounded.triple _ _ _).and ((@Bounded.all _ _ _).and (fair.and points))))
  · simp only [certificateDepth,Listing.prod_len,Listing.fin_len]
    exact Nat.le_refl _

omit [∀ i, DecidablePred (hit i)] in
private theorem witness_bound :
    Bounded (witnessDepth m A.states h r) (witnessTest A view lift hit).test := by
  unfold witnessDepth witnessTest
  rw [← witnesses_len A hit]
  exact (certificate_bound A view lift hit h palette).ex _

theorem verifier_bound :
    Bounded (verifierDepth m A.states h r) (witnessTest A view lift hit).decide := by
  apply Bounded.weaken
  · unfold WitnessTest.decide WitnessTest.verify
    apply Bounded.congr
    refine Bounded.ex (d := coloringDepth m A.states h r + (0 + (witnessDepth m A.states h r + 1) + 4)
      + 4) ?_ (Listing.fin (colors A hit)).option
    apply Bounded.congr
    letI : DecidablePred (@Prefix.follows l m r A hit) := fun x => by
      unfold Prefix.follows
      infer_instance
    exact (coloring_bound A view lift hit h palette).and
      ((Bounded.all _).and (witness_bound A view lift hit h palette).neg)
  · simp only [verifierDepth,option_len,Listing.fin_len,colors_size]
    exact Nat.le_refl _


omit palette

def verifierDimensions (l m q h r : Nat) :=
  iter (verifierDepth m q h r) (markedLetters l q r + 1)

set_option maxHeartbeats 1000000 in
theorem lastVerifier_bounds {l : Nat} {U V : Type} [DecidableEq U]
    (us : Listing U) (blank : U) (look : Fin l → U → V → Bool) (c : Syntax.Clause V)
    {h : Nat} (palette : ∀ q, (Syntax.Last.bad us look c).priority q ≤ h) :
    let A := Syntax.Last.bad us look c
    let V := (Syntax.Last.verifier us blank look c Syntax.factory).ordinary
    let b := verifierDimensions l (Syntax.Last.alphabet us l).elems.length
      A.states h c.tests.length
    V.states ≤ b ∧ ∀ q, V.priority q ≤ b := by
  let A := Syntax.Last.bad us look c
  let hit := Syntax.Last.hit us look c
  letI : ∀ i, DecidablePred (hit i) := fun i a => by
    unfold hit Syntax.Last.hit
    infer_instance
  let view := Syntax.Last.view us (l := l)
  let lift := Syntax.Last.lift us blank (l := l)
  exact (verifier_bound A view lift hit h palette).bound
    (markAlphabet l (eventTypes A hit).elems.length).read
    (Nat.le_succ_of_le (Nat.le_of_eq (markAlphabet_len A hit l)))
    (Nat.succ_pos _)

section Computation
open Pilot
variable {X : Type 1} {e : X → Store} {n : Nat} {l m q h r : X → Nat}

private theorem edgeCheckDepth_build (hm : Builds e n m) (hq : Builds e n q)
    (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => edgeCheckDepth (m x) (q x) (h x) (r x)) := by
  apply ((((hh.add ((constant 14).mul hr)).add (constant 24)).add
    (hm.mul (hq.mul (constant 2)))).succ).congr
  intro x
  simp only [edgeCheckDepth,Nat.zero_add]
  omega

private theorem edgePointDepth_build (hm : Builds e n m) (hq : Builds e n q)
    (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => edgePointDepth (m x) (q x) (h x) (r x)) :=
  ((((constant 2).mul ((constant 1).add (edgeCheckDepth_build hm hq hh hr))).add
    (constant 8))).add (constant 22)

private theorem edgeDepth_build (hm : Builds e n m) (hq : Builds e n q)
    (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => edgeDepth (m x) (q x) (h x) (r x)) :=
  let v := ((edgePointDepth_build hm hq hh hr).add (constant 4)).mul ((constant 2).pow hr)
  let w := (v.add (constant 4)).mul hq
  (((w.add (constant 4)).mul hq).add (constant 4)).mul (constant 2)

private theorem certificateDepth_build (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => certificateDepth (h x) (r x)) := by
  apply (hh.add (((constant 17).mul (hr.mul (constant 5))).add (constant 20))).congr
  intro x
  simp [certificateDepth,Nat.add_assoc]

private theorem witnessDepth_build (hm : Builds e n m) (hq : Builds e n q)
    (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => witnessDepth (m x) (q x) (h x) (r x)) :=
  ((certificateDepth_build hh hr).add (witnessLetters_build hm hq hr)).succ

private theorem coloringDepth_build (hm : Builds e n m) (hq : Builds e n q)
    (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => coloringDepth (m x) (q x) (h x) (r x)) :=
  let v := ((constant 8).add (colorStates_build hq hr)).succ
  let p := (profiles_build hq hr).pow (constant 2)
  ((((edgeDepth_build hm hq hh hr).add v).add (constant 4)).add p).succ

theorem verifierDepth_build (hm : Builds e n m) (hq : Builds e n q)
    (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => verifierDepth (m x) (q x) (h x) (r x)) :=
  let v := (((constant 0).add (witnessDepth_build hm hq hh hr).succ).add (constant 4))
  let p := profiles_build hq hr
  ((((coloringDepth_build hm hq hh hr).add v).add (constant 4)).add (p.mul p).succ).succ

theorem verifierDimensions_build (hl : Builds e n l) (hm : Builds e n m) (hq : Builds e n q)
    (hh : Builds e n h) (hr : Builds e n r) :
    Builds e n (fun x => verifierDimensions (l x) (m x) (q x) (h x) (r x)) :=
  iter_builds (verifierDepth_build hm hq hh hr) (markedLetters_build hl hq hr).succ

end Computation

section Monotone
open Pilot Pilot.Finite

private theorem powers {a b x y : Nat} (h : a ≤ b) (p : 0 < b) (k : x ≤ y) :
    a^x ≤ b^y :=
  Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right p k)

local macro "size_mono" : tactic => `(tactic|
  repeat first
  | assumption
  | apply Nat.le_refl
  | apply Nat.add_le_add
  | apply Nat.mul_le_mul
  | apply powers
  | apply Nat.mul_pos
  | apply Nat.pow_pos
  | solve | omega)

private theorem profiles_pos (q r : Nat) : 0 < profiles q r := by
  unfold profiles
  size_mono

private theorem profiles_mono {q r Q R : Nat} (qq : q ≤ Q) (rr : r ≤ R) :
    profiles q r ≤ profiles Q R := by
  unfold profiles
  size_mono

private theorem colorStates_mono {q r Q R : Nat} (qq : q ≤ Q) (rr : r ≤ R) :
    colorStates q r ≤ colorStates Q R := by
  have p := profiles_mono qq rr
  have pos := profiles_pos Q R
  unfold colorStates
  dsimp only
  size_mono

private theorem witnessLetters_mono {m q r M Q R : Nat} (mm : m ≤ M) (qq : q ≤ Q) (rr : r ≤ R) :
    witnessLetters m q r ≤ witnessLetters M Q R := by
  by_cases z : Q = 0
  · have eq : q = 0 := by omega
    simp [witnessLetters,eq,z]
  have posQ : 0 < Q := by omega
  have p := profiles_mono qq rr
  have pos := profiles_pos Q R
  have bl := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (32*32) (Nat.mul_le_mul (Nat.mul_le_mul p p) qq))
  have bp := Nat.mul_pos (by decide : 0 < 3)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pos pos) posQ) (by omega : 0 < 32*32))
  exact Nat.mul_le_mul mm (Nat.mul_le_mul qq (powers bl bp rr))

private theorem edgeDepth_mono {m q h r M Q H R : Nat}
    (mm : m ≤ M) (qq : q ≤ Q) (hh : h ≤ H) (rr : r ≤ R) :
    edgeDepth m q h r ≤ edgeDepth M Q H R := by
  have chk : edgeCheckDepth m q h r ≤ edgeCheckDepth M Q H R := by
    have d := Nat.add_le_add (Nat.mul_le_mul_right 14 rr) (Nat.le_refl 4)
    have v := Nat.add_le_add_right (Nat.add_le_add hh d) 20
    have w := Nat.mul_le_mul mm (Nat.mul_le_mul_right 2 qq)
    unfold edgeCheckDepth
    omega
  have point : edgePointDepth m q h r ≤ edgePointDepth M Q H R :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_left chk 1)) 8) 22
  have s := Nat.mul_le_mul (Nat.add_le_add_right point 4) (Nat.pow_le_pow_right (by decide : 0 < 2) rr)
  have left := Nat.mul_le_mul (Nat.add_le_add_right s 4) qq
  have right := Nat.mul_le_mul (Nat.add_le_add_right left 4) qq
  exact Nat.mul_le_mul_right 2 (Nat.add_le_add_right right 4)

private theorem verifierDepth_mono {m q h r M Q H R : Nat}
    (mm : m ≤ M) (qq : q ≤ Q) (hh : h ≤ H) (rr : r ≤ R) :
    verifierDepth m q h r ≤ verifierDepth M Q H R := by
  have d := edgeDepth_mono mm qq hh rr
  have w := witnessLetters_mono mm qq rr
  have c := colorStates_mono qq rr
  have p := profiles_mono qq rr
  have cert : certificateDepth h r ≤ certificateDepth H R := by
    have a := Nat.mul_le_mul_left 17 (Nat.mul_le_mul_right 5 rr)
    unfold certificateDepth
    omega
  have wit : witnessDepth m q h r ≤ witnessDepth M Q H R :=
    Nat.add_le_add_right (Nat.add_le_add cert w) 1
  have scan := Nat.add_le_add_right (Nat.add_le_add_left c 8) 1
  have col : coloringDepth m q h r ≤ coloringDepth M Q H R :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add d scan) 4)
      (Nat.pow_le_pow_left p 2)) 1
  have qcol := Nat.add_le_add_right (Nat.mul_le_mul p p) 1
  have verify := Nat.add_le_add_right (Nat.add_le_add col
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right wit 1) 0) 4)) 4
  exact Nat.add_le_add_right (Nat.add_le_add verify qcol) 1

theorem verifierDimensions_mono {l m q h r L M Q H R : Nat}
    (ll : l ≤ L) (mm : m ≤ M) (qq : q ≤ Q) (hh : h ≤ H) (rr : r ≤ R) :
    verifierDimensions l m q h r ≤ verifierDimensions L M Q H R := by
  unfold verifierDimensions
  refine Nat.le_trans (iter_base _ (b := markedLetters L Q R + 1) ?_)
    (iter_height (verifierDepth_mono mm qq hh rr) _)
  have p := profiles_mono qq rr
  unfold markedLetters events
  size_mono

variable {X : Type 1} {e : X → Store} {n : Nat} {l m q h r : X → Nat}

theorem verifierDimensions_major (hl : Major e n l) (hm : Major e n m) (hq : Major e n q)
    (hh : Major e n h) (hr : Major e n r) :
    Major e n (fun x => verifierDimensions (l x) (m x) (q x) (h x) (r x)) := by
  obtain ⟨L,buildL,leL⟩ := hl
  obtain ⟨M,buildM,leM⟩ := hm
  obtain ⟨Q,buildQ,leQ⟩ := hq
  obtain ⟨H,buildH,leH⟩ := hh
  obtain ⟨R,buildR,leR⟩ := hr
  exact ⟨_,verifierDimensions_build buildL buildM buildQ buildH buildR,fun x =>
    verifierDimensions_mono (leL x) (leM x) (leQ x) (leH x) (leR x)⟩

end Monotone
end Cost.Size

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Cost.Size.lastVerifier_bounds, ``Cost.Size.verifierDimensions_major] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
