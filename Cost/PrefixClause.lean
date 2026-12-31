import Cost.PrefixBMonitor
import Cost.PrefixProfile

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l m r : Nat} (A : Aut m) (view : Fin m → Fin l) (lift : Fin l → Fin m)
variable (hit : Fin r → Fin m → Prop)

abbrev colors (_hit : Fin r → Fin m → Prop) := Cascade.size (Profile.algebra A.states r) * Cascade.size (Profile.algebra A.states r)

def eventTypes : Listing (Fin r × Fin (colors A hit) × A.Q) :=
  .prod (.fin r) (.prod (.fin (colors A hit)) (.fin A.states))

def eventsFor (t : InputTree l) (bits : Addr → Bits (eventTypes A hit).elems.length) :=
  ∀ u k, let (i,c,q) := (eventTypes A hit).read k
    bits u k = true ↔ (profileReturns A view (lift ∘ t) hit).event c q (hit i) u

def labelsToMark (bits : Addr → Bits (eventTypes A hit).elems.length) :
    Marking A (colors A hit) r :=
  fun i c q u => bits u ((eventTypes A hit).code (i,c,q)) = true

/-- The remaining ordinary check on the supplied event and mark
labels. It verifies the exact event relation and excludes W. -/
structure ClauseVerifier where
  ordinary : Aut (markAlphabet l (eventTypes A hit).elems.length).elems.length
  correct : ∀ (t : InputTree l) (event marks : Addr → Bits (eventTypes A hit).elems.length),
    ordinary.accepts (markInput t event marks) ↔
      eventsFor A view lift hit t event ∧
      (∀ i c q u, labelsToMark A hit marks i c q u →
        (profileReturns A view (lift ∘ t) hit).event c q (hit i) u) ∧
      ¬ HasWitness (profileReturns A view (lift ∘ t) hit) hit (labelsToMark A hit marks)

theorem markOp_congr {e e' m m' : Nat → Prop} (em : ∀ i, e i ↔ e' i)
    (mm : ∀ i, m i ↔ m' i) : markOp e m = markOp e' m' := by
  have eEq : e=e' := funext (fun i => propext (em i))
  have mEq : m=m' := funext (fun i => propext (mm i))
  rw [eEq,mEq]

theorem ClauseVerifier.low_iff (K : ClauseVerifier A view lift hit) (t : InputTree l) (b : Nat) :
    (BMonitor.machine K.ordinary).low t b ↔ ClauseLow (profileReturns A view (lift ∘ t) hit) hit b := by
  classical
  rw [BMonitor.machine_iff]
  let R := profileReturns A view (lift ∘ t) hit
  constructor
  · rintro ⟨event,marks,acc,counts⟩
    obtain ⟨exactEvents,valid,noW⟩ := (K.correct t event marks).mp acc
    refine ⟨labelsToMark A hit marks,valid,noW,fun i c q δ n => ?_⟩
    let k := (eventTypes A hit).code (i,c,q)
    have h := counts δ k n
    have eq (j) : event (pref δ j) k = true ↔ R.event c q (hit i) (pref δ j) := by
      have := exactEvents (pref δ j) k
      simpa only [k,Listing.read_code] using this
    rw [markOp_congr eq (fun j => Iff.rfl)] at h
    exact h
  · rintro ⟨mark,valid,noW,counts⟩
    let event (u : Addr) (k : (eventTypes A hit).Id) :=
      let (i,c,q) := (eventTypes A hit).read k
      decide (R.event c q (hit i) u)
    let marks (u : Addr) (k : (eventTypes A hit).Id) :=
      let (i,c,q) := (eventTypes A hit).read k
      decide (mark i c q u)
    have same : labelsToMark A hit marks = mark := by
      funext i c q u
      apply propext
      simp [labelsToMark,marks]
    have ordinary : K.ordinary.accepts (markInput t event marks) := (K.correct _ _ _).mpr
      ⟨by simp [eventsFor,event,R],
        by rw [same]; exact valid,by rw [same]; exact noW⟩
    refine ⟨event,marks,ordinary,fun δ k n => ?_⟩
    generalize key : (eventTypes A hit).read k = z
    obtain ⟨i,c,q⟩ := z
    have h := counts i c q δ n
    have ce (j) : event (pref δ j) k = true ↔ R.event c q (hit i) (pref δ j) := by
      simp [event,key]
    have cm (j) : marks (pref δ j) k = true ↔ mark i c q (pref δ j) := by
      simp [marks,key]
    rw [markOp_congr ce cm]
    exact h

theorem clauseBound_mono {a b d r : Nat} (le : a ≤ b) :
    clauseBound A d r a ≤ clauseBound A d r b := by
  have l : 2+2*a*A.states ≤ 2+2*b*A.states :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)) _
  have g : (2+2*a*A.states)^d ≤ (2+2*b*A.states)^d := Nat.pow_le_pow_left l _
  unfold clauseBound clauseStretch
  exact Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right g _)))) _

/-- Compile the last-block comparison after the ordinary checker has
been supplied. The correction is uniform in the visible input. -/
theorem ClauseVerifier.comparison (K : ClauseVerifier A view lift hit) (t : InputTree l) (b : Nat) :
    ((¬ Counterexample A view (lift ∘ t) hit (b+1)) → (BMonitor.machine K.ordinary).low t b) ∧
    ((BMonitor.machine K.ordinary).low t b →
      ¬ Counterexample A view (lift ∘ t) hit (clauseBound A (colors A hit) r (b+1)+1)) := by
  rw [K.low_iff]
  exact clause_comparison hit (profileReturns A view (lift ∘ t) hit) b

end Cost.Prefix
