import Cost.ReverseSyntax
import Cost.BTree

/-! Exact reverse translations for the two-block prefixes on free inputs.
The finite letter test P reads the k free bits at the current node.
For every input satisfying Codes P X t the same formula works at all
thresholds. No equality on the S machine's moves or counters is needed. -/
namespace Cost.Reverse
open Index Index.Factor
open Cost.Syntax
open Rules (paint)
open Cost.Prefix (addressRun addressRun_child covers_address)

variable {l k : Nat} {X : Four.Sets k} {t : InputTree l}

section B
variable (B : BTree l) (P : Four.Block k → Fin l → Bool)

def asSOp : BOp → SOp
  | .clear => .clear
  | .hold => .hold
  | .incrementCheck => .increment

theorem advance_asSOp (o : BOp) (n : Nat) :
    Sharp.advance (asSOp o) n = o.apply n := by cases o <;> rfl

def bRules : Rules (Fin l × B.Q × B.U) B.C where
  init z := B.initial z.2.1
  step z d w := B.enabled z.1 z.2.1 z.2.2 &&
    decide (w.2.1 = B.target z.1 z.2.1 z.2.2 d)
  color z d := (B.color z.1 z.2.1 z.2.2 d).val
  action z d c := asSOp (B.ops z.1 z.2.1 z.2.2 d c)

def bFormula : Formula Empty k :=
  (bRules B).bF (.prod (.fin _) (.fin _)) (.fin _) P

theorem bFormula_order : Blocks.InOrder [true,false] (bFormula B P) :=
  Rules.bF_order ..

private theorem bValid (ρ : Addr → B.Q × B.U) :
    (bRules B).Valid (paint t ρ) ↔
      B.initial (ρ []).1 = true ∧
      (∀ u d, B.enabled (t u) (ρ u).1 (ρ u).2 = true ∧
        (ρ (u++[d])).1 = B.target (t u) (ρ u).1 (ρ u).2 d) ∧
      ∀ δ : Word.Ray, MaxEven (fun i =>
        let u := Odd.pref δ i
        (B.color (t u) (ρ u).1 (ρ u).2 (δ i)).val) := by
  simp only [Rules.Valid,bRules,paint,Bool.and_eq_true,decide_eq_true_eq]

private theorem bValue (ρ : Addr → B.Q × B.U) (c : B.C) (u : Addr) (d : Bool) :
    value ((bRules B).op (paint t ρ) c) (u++[d]) =
      (B.ops (t u) (ρ u).1 (ρ u).2 d c).apply (value ((bRules B).op (paint t ρ) c) u) := by
  rw [value_child]
  exact advance_asSOp ..

theorem bFormula_iff (ht : Codes P X t) (b : Nat) :
    (bFormula B P).eval b (Computation.env X) ↔ B.low t b := by
  rw [bFormula,Rules.bF_iff _ _ _ _ ht]
  constructor
  · rintro ⟨ρ,ok,cap⟩
    obtain ⟨init,step,par⟩ := (bValid B ρ).mp ok
    exact ⟨⟨fun u => (ρ u).1,fun u => (ρ u).2,
      fun u c => value ((bRules B).op (paint t ρ) c) u,
      init,rfl,fun u => (step u false).1,fun u d => (step u d).2,
      fun u d => funext (fun c => bValue B ρ c u d),fun u c => cap c u,par⟩⟩
  · rintro ⟨r⟩
    let ρ (u : Addr) := (r.q u,r.a u)
    refine ⟨ρ,(bValid B ρ).mpr ⟨r.init,fun u d => ⟨r.legal u,r.step u d⟩,r.parity⟩,?_⟩
    intro c u
    have e : value ((bRules B).op (paint t ρ) c) u = r.count u c := by
      induction u using Labeling.snocInd with
      | nil => rw [r.zero]; rfl
      | snoc u d ih => rw [bValue,ih,r.update]; rfl
    exact e ▸ r.cap u c

end B

section S
variable (S : STree l) (P : Four.Block k → Fin l → Bool)

def sRules : Rules (Fin l × S.Q × S.M) S.C :=
  letI := S.stateEq
  { init := fun z => decide (z.2.1 = S.start)
    step := fun z d w => S.legal z.2.1 z.1 z.2.2 d &&
      decide (w.2.1 = S.next z.2.1 z.1 z.2.2 d)
    color := fun z => S.priority z.2.1 z.1 z.2.2
    action := fun z => S.action z.2.1 z.1 z.2.2 }

def sFormula : Formula Empty k :=
  (sRules S).sF (S.states.prod S.moves) S.counters P

theorem sFormula_order : Blocks.InOrder [false,true] (sFormula S P) :=
  Rules.sF_order ..

private theorem sValid (ρ : Addr → S.Q × S.M) :
    (sRules S).Valid (paint t ρ) ↔
      (ρ []).1 = S.start ∧
      (∀ u d, S.legal (ρ u).1 (t u) (ρ u).2 d = true ∧
        (ρ (u++[d])).1 = S.next (ρ u).1 (t u) (ρ u).2 d) ∧
      ∀ δ : Word.Ray, MaxEven (fun i =>
        let u := Odd.pref δ i
        S.priority (ρ u).1 (t u) (ρ u).2 (δ i)) := by
  simp only [Rules.Valid,sRules,paint,Bool.and_eq_true,decide_eq_true_eq]

private theorem along (ρ : Addr → S.Q × S.M)
    (root : (ρ []).1 = S.start)
    (step : ∀ u d, (ρ (u++[d])).1 = S.next (ρ u).1 (t u) (ρ u).2 d)
    (δ : Word.Ray) (i : Nat) :
    S.rayState t (fun u => (ρ u).2) δ i = (ρ (Odd.pref δ i)).1 := by
  induction i with
  | zero => exact root.symm
  | succ i ih => rw [STree.rayState,ih,Odd.pref_succ,step]

private theorem high_iff (t : InputTree l) (b : Nat) :
    S.high t b ↔
      ∃ ρ : Addr → S.Q × S.M, (sRules S).Valid (paint t ρ) ∧
        ∀ c y d, (sRules S).op (paint t ρ) c y d = .checkReset →
          b < value ((sRules S).op (paint t ρ) c) y := by
  constructor
  · rintro ⟨a,h⟩
    let q := addressRun S.start (fun u z d => S.next z (t u) (a u) d)
    let ρ (u : Addr) := (q u,a u)
    have step : ∀ u d, (ρ (u++[d])).1 = S.next (ρ u).1 (t u) (ρ u).2 d :=
      addressRun_child S.start (fun u z d => S.next z (t u) (a u) d)
    have same (δ i) : S.rayState t a δ i = q (Odd.pref δ i) := along S ρ rfl step δ i
    have ray := h
    simp only [STree.rayHigh,same] at ray
    refine ⟨ρ,(sValid S ρ).mpr ⟨rfl,?_,fun δ => (ray δ).2.1⟩,?_⟩
    · intro u d
      obtain ⟨δ,node,dir⟩ := covers_address u d
      exact ⟨by simpa only [node,dir] using (ray δ).1 u.length,step u d⟩
    · intro c y d chk
      obtain ⟨δ,node,dir⟩ := covers_address y d
      have hh := (ray δ).2.2 c y.length (by simpa only [node,dir,Rules.op,sRules,paint,ρ] using chk)
      rw [← node,value_ray]
      exact hh
  · rintro ⟨ρ,ok,large⟩
    obtain ⟨root,step,par⟩ := (sValid S ρ).mp ok
    refine ⟨fun u => (ρ u).2,fun δ => ?_⟩
    simp only [STree.rayHigh,along S ρ root (fun u d => (step u d).2)]
    refine ⟨fun i => (step _ _).1,par δ,fun c i chk => ?_⟩
    have hh := large c (Odd.pref δ i) (δ i) chk
    rw [value_ray] at hh
    exact hh

theorem sFormula_iff (ht : Codes P X t) (b : Nat) :
    (sFormula S P).eval b (Computation.env X) ↔ ¬ S.high t b := by
  rw [sFormula,Rules.sF_iff _ _ _ _ ht,high_iff]
  simp only [Rules.inspect,Bool.true_eq_false,false_or,not_exists,not_and]
  apply forall_congr'
  intro ρ
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨c,y,⟨d,chk⟩,le⟩ large
    exact Nat.not_lt_of_le le (large c y d chk)
  · intro no
    apply Classical.byContradiction
    intro bad
    exact no (fun c y d chk => Nat.lt_of_not_ge
      (fun le => bad ⟨c,y,⟨d,chk⟩,le⟩))

end S
end Cost.Reverse

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Cost.Reverse.bFormula_iff, ``Cost.Reverse.sFormula_iff,
      ``Cost.Reverse.bFormula_order, ``Cost.Reverse.sFormula_order] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
