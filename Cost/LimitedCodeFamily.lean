import Cost.PilotComplete

/-! Leave the first set of the five-set reduction free. The matrix
contains the safety check, so a failed safety certificate or a failed
parameter test gives cost zero. -/
namespace Cost.Machine.Shape.Five
open Index Row Row.Binary External

variable {α C : Type} [Inhabited α] [DecidableEq α] (ls : Listing α)
    (A : Safety α) (M : System α C)

/-- A bound for the actual decoded input suffices. No uniformity
across the different input trees is needed. -/
theorem tupleAt (sh : ∀ t, A.Accepts t → structural.Accepts t)
    (n b : Nat) (T : Address → Input α A)
    (h : let t := fun u => (T u).1
         safetyLocal A t (fun u => (T u).2) ∧ UnaryFormula.Extra M t n → FixedCost t b) :
    ∃ X, ∀ U, ∃ P Z, Matrix M A n T X U P Z ∧ AtMost Z b := by
  let t := fun u => (T u).1
  by_cases good : safetyLocal A t (fun u => (T u).2) ∧ UnaryFormula.Extra M t n
  · have safe := (safety_iff A t).mp ⟨_,good.1⟩
    have yes : point t b := by
      by_cases gd : RawGuard t
      · exact point_right t b gd (h good)
      · exact point_outside t b (fun clean =>
          gd ((Projection.Guard.path_guard ..).mpr ⟨sh t safe,clean⟩))
    obtain ⟨X,test⟩ := yes
    refine ⟨X,fun U => ?_⟩
    obtain ⟨P,Z,clear,small⟩ := test U
    exact ⟨P,Z,fun _ => clear,small⟩
  · exact ⟨fun _ => ((false,false,false),(false,.start),Instruction.init),
      fun _ => ⟨dummy,fun _ => False,fun e => False.elim (good e),[],Nat.zero_le _,by simp⟩⟩

theorem packed_finite (sh : ∀ t, A.Accepts t → structural.Accepts t) (n : Nat) (T : Bits) :
    ∃ b X, ∀ U, ∃ P Z, Rel A M n (unpack ls A (assign T X U P Z)) ∧
      AtMost (fun u => Z u = true) b := by
  classical
  let t := (tCodec ls A).decode T
  obtain ⟨b,h,_⟩ := finite M (fun u => (t u).1)
  obtain ⟨X,yes⟩ := tupleAt A M sh n b t (fun _ => h)
  obtain ⟨x,xEq⟩ := (xCodec ls).onto X
  refine ⟨b,x,fun u => ?_⟩
  obtain ⟨P,Z,r,le⟩ := yes (uCodec.decode u)
  obtain ⟨p,pEq⟩ := pCodec.onto P
  let z := fun a => decide (Z a)
  have zEq : (fun a => z a = true) = Z := funext fun _ => propext decide_eq_true_iff
  refine ⟨p,z,?_⟩
  rw [rel_eq,xEq,pEq,zEq]
  exact ⟨r,le⟩

/-- Strengthen the existing generator by pointwise finiteness of
the open three-block formula on *all* assignments. -/
theorem finite_generator :
    ∃ (Φ : Template) (K : Bool → Template) (B : Bool → FO),
      (∀ i, Closed (expand Φ K B i)) ∧
      (∀ i T, ∃ b, Value (expand Φ K B i) T b) ∧ Family Φ K B = Sim.single := by
  classical
  obtain ⟨c,body⟩ := Sim.body_exists
  let m := Pilot.width c + 2
  let p := Sim.machine c
  have found (x j : Nat) : Halts (TM.system p m) x j ↔ ∃ t, Sim.found x j t = true := by
    rw [TM.halts_iff]
    exact Sim.loop_iff (m := m+2) (by unfold m; omega) (by unfold m; omega) body x j
  let L := TM.alphabet p m
  let D := domain p m
  let N := TM.system p m
  obtain ⟨Φ,K,B,eq⟩ := contexts L D N
  refine ⟨Φ.close,K.compile,B.compile,fun i => ?_,fun i T => ?_,?_⟩
  · unfold expand
    rw [K.iter_compile]
    exact Φ.closed _ (unary_scoped _)
  · have sh : ∀ t, D.Accepts t → structural.Accepts t :=
      fun t h => ((Safety.both_iff structural t _).mp h).1
    have e : expand Φ.close K.compile B.compile i = (Φ.fill (K.iter B i)).close := by
      simp only [expand,K.iter_compile,Context.close,Template.insert,Context.insert_compile,Unary.close]
    simp only [e,Value,Unary.closed,eq]
    exact packed_finite L D N sh i T
  · rw [family,← (identify _ found).1,← (identify_problems p m).1]
    funext n
    apply propext
    apply exists_congr
    intro b
    rw [← Five.exact,← quantified_iff L]
    simp only [Unary.closed,eq,Quantified]
    exact Iff.rfl

end Cost.Machine.Shape.Five
