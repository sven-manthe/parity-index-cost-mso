import Cost.MachineFiberSyntax

/-! Reductions to constructor codes of domains for a fixed pair of
everywhere finite costs. The domain formula need only agree with the
machine restriction on guarded inputs, since both costs vanish outside. -/
namespace Cost.Machine.Shape.Five.External
open Pilot

def CompareOn (F J D : FO) :=
  ∀ b, ∃ c, ∀ T, Restricted D T → Value J T b → Value F T c

def DomCode (F J : FO) (i : Nat) :=
  ∃ D, Closed D ∧ D.number = i ∧ CompareOn F J D

def EqCode (F J : FO) (i : Nat) :=
  ∃ D, Closed D ∧ D.number = i ∧ CompareOn F J D ∧ CompareOn J F D

theorem dom_code (F J D : FO) (cl : Closed D) : DomCode F J D.number ↔ CompareOn F J D := by
  constructor
  · rintro ⟨G,_,eq,h⟩
    rwa [← (FO.injective G D).mp eq]
  · exact fun h => ⟨D,cl,rfl,h⟩

theorem eq_code (F J D : FO) (cl : Closed D) :
    EqCode F J D.number ↔ CompareOn F J D ∧ CompareOn J F D := by
  constructor
  · rintro ⟨G,_,eq,h⟩
    rwa [← (FO.injective G D).mp eq]
  · exact fun h => ⟨D,cl,rfl,h⟩

theorem change_domain (p : List Pilot.Op) (m x : Nat) (F J D : FO)
    (off : ∀ T b, ¬ RawGuard ((raw (TM.alphabet p m)).decode T) → Value F T b)
    (agree : ∀ T, RawGuard ((raw (TM.alphabet p m)).decode T) →
      (Restricted D T ↔ Domain p m x T)) :
    CompareOn F J D ↔ Dominates p m F J x := by
  constructor
  · intro test b
    obtain ⟨c,h⟩ := test b
    refine ⟨c,fun T dom small => ?_⟩
    by_cases g : RawGuard ((raw (TM.alphabet p m)).decode T)
    · exact h T ((agree T g).mpr dom) small
    · exact off T c g
  · intro test b
    obtain ⟨c,h⟩ := test b
    refine ⟨c,fun T dom small => ?_⟩
    by_cases g : RawGuard ((raw (TM.alphabet p m)).decode T)
    · exact h T ((agree T g).mp dom) small
    · exact off T c g

theorem source_codes :
    ∃ (F J : FO) (Φ : Template) (K : Bool → Template) (B : Bool → FO),
      Closed F ∧ Closed J ∧ (∀ T, ∃ b, Value F T b ∧ Value J T b) ∧
      ∀ x, let D := expand Φ K B x
           Closed D ∧ (DomCode F J D.number ↔ Sim.all x) ∧ (EqCode F J D.number ↔ Sim.all x) := by
  obtain ⟨c,body⟩ := Sim.body_exists
  let m := width c + 2
  let p := Sim.machine c
  have found (x j : Nat) : Halts (TM.system p m) x j ↔ ∃ t, Sim.found x j t = true := by
    rw [TM.halts_iff]
    exact Sim.loop_iff (m := m+2) (by unfold m; omega) (by unfold m; omega) body x j
  letI := TM.letterEq p m
  obtain ⟨F,J,same⟩ := fixed (TM.alphabet p m) (TM.system p m)
  have f := fun T b => (same T b).1
  have j := fun T b => (same T b).2
  obtain ⟨Φ,K,B,cl,agree⟩ := domains p m
  refine ⟨F.close,J.close,Φ,K,B,closed _,closed _,fun T => ?_,fun x => ?_⟩
  · obtain ⟨b,h,k⟩ := finite (TM.system p m) ((raw (TM.alphabet p m)).decode T)
    exact ⟨b,(f ..).mpr h,(j ..).mpr k⟩
  · have offF (T b) (bad : ¬ RawGuard ((raw (TM.alphabet p m)).decode T)) :
        Value F.close T b := (f ..).mpr (fun g => False.elim (bad g))
    have offJ (T b) (bad : ¬ RawGuard ((raw (TM.alphabet p m)).decode T)) :
        Value J.close T b := (j ..).mpr (.inl (fun g => False.elim (bad g)))
    have e := (change_domain p m x F.close J.close _ offF (agree x)).trans
      (comparison p m _ _ _ _ f j x)
    have r := (change_domain p m x J.close F.close _ offJ (agree x)).trans
      (comparison p m _ _ _ _ j f x)
    have one : Compared p m = Sim.all :=
      (identify_problems p m).2.1.trans (identify _ found).2.1
    have both : Both p m = Sim.all :=
      (identify_problems p m).2.2.trans (identify _ found).2.2
    exact ⟨cl x,((dom_code _ _ _ (cl x)).trans e).trans (iff_of_eq (congrFun one x)),
      ((eq_code _ _ _ (cl x)).trans (and_congr e r)).trans (iff_of_eq (congrFun both x))⟩

theorem not_sigma (P : Problem) (Φ : Template) (K : Bool → Template) (B : Bool → FO)
    (eq : ∀ i, P (expand Φ K B i).number ↔ Sim.all i) : ¬ SigmaOne P := by
  classical
  rintro ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := Sim.tag dec
  let code := fun i => (expand Φ K B i).number
  let r := fun i (_ : Nat) t => Sim.found (pair a (code i)) 0 t
  have computes : Decides (fun i j t => r i j t = true) := by
    have first : Builds Sim.testEnv 3 (fun x => x.1) :=
      (proj (i := 0) (by decide)).congr (by intro; rfl)
    have third : Builds Sim.testEnv 3 (fun x => x.2.2) :=
      (proj (i := 2) (by decide)).congr (by intro; rfl)
    have f := (constant a).pair (expand_build Φ K B first)
    have built := Sim.found_build f (constant 0) third
    unfold Decides
    simpa [r,code] using built.machine
  exact Sim.all_not_sigma ⟨_,computes,fun i =>
    (eq i).symm.trans ((h (code i)).trans (test (code i) 0).symm)⟩

theorem hard_codes :
    ∃ F J, Closed F ∧ Closed J ∧ (∀ T, ∃ b, Value F T b ∧ Value J T b) ∧
      (∀ R, PiTwo R → ∃ f, Computable f ∧ (∀ i, IsCode (f i)) ∧
        (∀ i, DomCode F J (f i) ↔ R i) ∧ (∀ i, EqCode F J (f i) ↔ R i)) ∧
      ¬ SigmaOne (DomCode F J) ∧ ¬ SigmaOne (EqCode F J) := by
  obtain ⟨F,J,Φ,K,B,clF,clJ,finite,eq⟩ := source_codes
  refine ⟨F,J,clF,clJ,finite,?_,not_sigma _ Φ K B (fun i => (eq i).2.1),
    not_sigma _ Φ K B (fun i => (eq i).2.2)⟩
  rintro R ⟨Q,dec,h⟩
  obtain ⟨a,test⟩ := Sim.tag dec
  have id : Builds (fun x _ => x) 1 (fun x => x) := proj (i := 0) (by decide)
  have reduce (i) : Sim.all (pair a i) ↔ R i := (forall_congr' (test i)).trans (h i).symm
  exact ⟨fun i => (expand Φ K B (pair a i)).number,
    (expand_build Φ K B ((constant a).pair id)).machine,
    fun i => ⟨_,(eq _).1,rfl⟩,fun i => (eq _).2.1.trans (reduce i),
    fun i => (eq _).2.2.trans (reduce i)⟩

end Cost.Machine.Shape.Five.External
