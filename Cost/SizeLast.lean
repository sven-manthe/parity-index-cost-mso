import Cost.SizeLastAlgebra
import Cost.SizePaint

/-! Common bounds for every CNF clause, their conjunction, and the
correction of a supplied threshold in the universal last block. -/
namespace Cost.Size
open Index Index.Factor
open Cost.Prefix Cost.Syntax
open Pilot Pilot.Finite

private theorem powers {a b x y : Nat} (h : a ≤ b) (p : 0 < b) (k : x ≤ y) :
    a^x ≤ b^y :=
  Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right p k)

private theorem profile_mono {q r Q R : Nat} (qq : q ≤ Q) (rr : r ≤ R) :
    profiles q r ≤ profiles Q R := by
  have two : 0 < 2 := by decide
  have a := Nat.pow_le_pow_right two qq
  have b := Nat.pow_le_pow_right two rr
  have ap : 0 < 2^Q := Nat.pow_pos two
  unfold profiles
  exact powers (powers a ap b) (Nat.pow_pos ap) qq

private theorem events_mono {q r Q R : Nat} (qq : q ≤ Q) (rr : r ≤ R) :
    events q r ≤ events Q R :=
  let p := profile_mono qq rr
  Nat.mul_le_mul rr (Nat.mul_le_mul (Nat.mul_le_mul p p) qq)

private theorem monitorSize_mono {q c Q C : Nat} (qq : q ≤ Q) (cc : c ≤ C) :
    monitorSize q c ≤ monitorSize Q C := by
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) cc
  have v := Nat.mul_le_mul qq (Nat.mul_le_mul p p)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add v (Nat.mul_le_mul v v)) cc) qq

def badCap (l u w : Nat) := iter (13*w+1) (l*u+1)

theorem lastBad_bounds {l : Nat} {U V : Type} (us : Listing U)
    (look : Fin l → U → V → Bool) (c : Clause V) {w : Nat} (le : weight c.ordinary ≤ w) :
    (Last.bad us look c).states ≤ badCap l us.elems.length w ∧
      ∀ q, (Last.bad us look c).priority q ≤ badCap l us.elems.length w := by
  have alpha : (Last.alphabet us l).elems.length = l*us.elems.length := by
    simp [Last.alphabet,Listing.prod_len,Listing.fin_len]
  have size := (mso c.ordinary (Formula.env ∘ Last.read us look)).neg.weaken
    (Nat.succ_le_succ (Nat.mul_le_mul_left 13 le))
  exact size.bound id (Nat.le_succ_of_le (Nat.le_of_eq alpha)) (Nat.succ_pos _)

private def clauseCap (l u w : Nat) :=
  let q := badCap l u w
  monitorSize (verifierDimensions l (l*u) q q w) (events q w)

def lastCap (l u w : Nat) := productIter (2^w) (clauseCap l u w + 1)

attribute [local irreducible] Last.bad Last.verifier
private theorem comparison_machine {l : Nat} {U V : Type} [DecidableEq U]
    (us : Listing U) (blank : U) (look : Fin l → U → V → Bool) (c : Clause V) (make : Factory) :
    (Last.comparison us blank look c (@make)).machine =
      @BMonitor.machine l (eventTypes (Last.bad us look c) (Last.hit us look c)).elems.length
        (Last.verifier us blank look c (@make)).ordinary := rfl

set_option maxHeartbeats 1000000 in
private theorem comparison_fits {l : Nat} {U V : Type} [DecidableEq U]
    (us : Listing U) (blank : U) (look : Fin l → U → V → Bool)
    (c : Clause V) {w : Nat} (wo : weight c.ordinary ≤ w) (wt : c.tests.length ≤ w) :
    Fits (Last.comparison us blank look c (@Syntax.factory)).machine (clauseCap l us.elems.length w) := by
  let A := Last.bad us look c
  let hit := Last.hit us look c
  let K := (Last.verifier us blank look c (@Syntax.factory)).ordinary
  let Q := badCap l us.elems.length w
  let D := verifierDimensions l (Last.alphabet us l).elems.length A.states Q c.tests.length
  have ⟨st,pr⟩ := lastBad_bounds us look c wo
  have hk : K.states ≤ D ∧ ∀ q, K.priority q ≤ D := lastVerifier_bounds us blank look c (h := Q) pr
  have alpha : (Last.alphabet us l).elems.length = l*us.elems.length := by
    simp [Last.alphabet,Listing.prod_len,Listing.fin_len]
  have le : D ≤ verifierDimensions l (l*us.elems.length) Q Q w :=
    verifierDimensions_mono (Nat.le_refl l) (Nat.le_of_eq alpha) st (Nat.le_refl Q) wt
  have ev : (eventTypes A hit).elems.length ≤ events Q w := by
    rw [events_len A hit]
    exact events_mono st wt
  rw [comparison_machine]
  have fit : Fits (@BMonitor.machine l (eventTypes A hit).elems.length K) (clauseCap l us.elems.length w) :=
    fits_mono (@monitor_fits l (eventTypes A hit).elems.length D K hk.1 hk.2) (monitorSize_mono le ev)
  exact fit

theorem last_fits {l : Nat} {U V : Type} [DecidableEq U]
    (us : Listing U) (blank : U) (look : Fin l → U → V → Bool) (p : Matrix V) :
    Fits (Last.result us blank look p).machine (lastCap l us.elems.length (weightM p)) := by
  change Fits (clauseProduct ((p.cnf.map (fun c => Last.comparison us blank look c (@Syntax.factory))).map
    ClauseComparison.machine)) _
  rw [List.map_map]
  let xs := p.cnf.map (fun c => (Last.comparison us blank look c (@Syntax.factory)).machine)
  have length : xs.length ≤ 2^weightM p := by simpa [xs] using cnf_length p
  apply fits_mono (clauseProduct_fits xs (Nat.succ_pos (clauseCap l us.elems.length (weightM p))) ?_)
    (productIter_height length _)
  intro B mem
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
  obtain ⟨wo,wt⟩ := clause_size p c hc
  exact fits_mono (comparison_fits us blank look c wo wt) (Nat.le_succ _)

private def clauseCorrection (q h r b : Nat) := 2^(r * (r*((2+2*(b+1)*q)^h+1)))

def lastCorrection (l u w b : Nat) :=
  let q := badCap l u w
  let d := profiles q w
  b + clauseCorrection q (d*d) w b

private theorem clauseCorrection_mono {q h r Q H R b : Nat} (qq : q ≤ Q) (hh : h ≤ H) (rr : r ≤ R) :
    clauseCorrection q h r b ≤ clauseCorrection Q H R b := by
  have hp := Nat.mul_le_mul_left (2*(b+1)) qq
  have pow := powers (Nat.add_le_add_left hp 2) (by omega : 0 < 2+2*(b+1)*Q) hh
  unfold clauseCorrection
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul rr (Nat.mul_le_mul rr (Nat.succ_le_succ pow)))

theorem last_correction_le {l : Nat} {U V : Type} [DecidableEq U]
    (us : Listing U) (blank : U) (look : Fin l → U → V → Bool) (p : Matrix V) (b : Nat) :
    (Last.result us blank look p).correction b ≤ lastCorrection l us.elems.length (weightM p) b := by
  change (p.cnf.map (fun c => Last.comparison us blank look c (@Syntax.factory))).foldr
    (fun c acc => max (c.correction b) acc) b ≤ _
  apply foldMax_le _ _ (Nat.le_add_right ..)
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  obtain ⟨wo,wt⟩ := clause_size p c hc
  have st := (lastBad_bounds us look c wo).1
  have pr := profile_mono st wt
  let A := Last.bad us look c
  let hit := Last.hit us look c
  change clauseBound A (colors A hit) c.tests.length (b+1) ≤ _
  apply Nat.le_trans (Nat.sub_le ..)
  have corr := clauseCorrection_mono (b := b) st (Nat.mul_le_mul pr pr) wt
  rw [← colors_size A hit] at corr
  exact Nat.le_trans corr (Nat.le_add_left ..)

section Computation
variable {X : Type 1} {e : X → Store} {n : Nat}
private theorem num (i : Nat) : Major e n (fun _:X => i) := major (constant i)

variable {l u w b : X → Nat}

theorem badCap_major (hl : Major e n l) (hu : Major e n u) (hw : Major e n w) :
    Major e n (fun x => badCap (l x) (u x) (w x)) :=
  iter_major ((num 13).mul hw).succ (hl.mul hu).succ

private theorem profile_major {q r : X → Nat} (hq : Major e n q) (hr : Major e n r) :
    Major e n (fun x => profiles (q x) (r x)) :=
  (((num 2).pow hq).pow ((num 2).pow hr)).pow hq

private theorem event_major {q r : X → Nat} (hq : Major e n q) (hr : Major e n r) :
    Major e n (fun x => events (q x) (r x)) :=
  let p := profile_major hq hr
  hr.mul ((p.mul p).mul hq)

theorem lastCap_major (hl : Major e n l) (hu : Major e n u) (hw : Major e n w) :
    Major e n (fun x => lastCap (l x) (u x) (w x)) :=
  let q := badCap_major hl hu hw
  let v := verifierDimensions_major hl (hl.mul hu) q q hw
  productIter_major ((num 2).pow hw) (monitorSize_major v (event_major q hw)).succ

theorem lastCorrection_major (hl : Major e n l) (hu : Major e n u) (hw : Major e n w)
    (hb : Major e n b) : Major e n (fun x => lastCorrection (l x) (u x) (w x) (b x)) :=
  let q := badCap_major hl hu hw
  let d := profile_major q hw
  let block := (((num 2).add (((num 2).mul hb.succ).mul q)).pow (d.mul d)).succ
  hb.add ((num 2).pow (hw.mul (hw.mul block)))

theorem lastMajor {U V : X → Type} [∀ x, DecidableEq (U x)]
    (us : ∀ x, Listing (U x)) (blank : ∀ x, U x) (look : ∀ x, Fin (l x) → U x → V x → Bool)
    (p : ∀ x, Matrix (V x))
    (hl : Major e n l) (hu : Major e n (fun x => (us x).elems.length))
    (hp : Major e n (fun x => weightM (p x))) :
    let C x := Last.result (us x) (blank x) (look x) (p x)
    Major e n (fun x => (C x).machine.states) ∧
    Major e n (fun x => (C x).machine.actions) ∧
    Major e n (fun x => (C x).machine.digits) ∧
    Major e n (fun x => (C x).machine.pairs) ∧
    (∀ {b : X → Nat}, Major e n b → Major e n (fun x => (C x).correction (b x))) := by
  let fit x := last_fits (us x) (blank x) (look x) (p x)
  let bound := lastCap_major hl hu hp
  exact ⟨bound.mono (fun x => (fit x).1),bound.mono (fun x => (fit x).2.1),
    bound.mono (fun x => (fit x).2.2.1),bound.mono (fun x => (fit x).2.2.2),
    fun hb => (lastCorrection_major hl hu hp hb).mono (fun x =>
      last_correction_le (us x) (blank x) (look x) (p x) _)⟩

end Computation
end Cost.Size

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Cost.Size.lastMajor, ``Cost.Size.last_correction_le] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
