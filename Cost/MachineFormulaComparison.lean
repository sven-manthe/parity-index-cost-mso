import Cost.MachineFormulaCost
import Cost.MachineTwoNames
import Cost.MachineTreeTables

/-! External comparison of a single fixed pair of formulas. The
input is one set decoded into typed binary labels. Only the safety
domain varies. The generator on typed labels is Domains.domains. -/
namespace Cost.Machine.Shape.Five.External
open Index Row.Binary

variable {α : Type} (ls : Listing α) (A : Safety α)

def Restricted (F : FO) (T : Bits) :=
  ∃ X, F.eval (assign T X X X X) (fun _ => [])

def checks (w : Address → Input α A) := safetyLocal A (fun u => (w u).1) (fun u => (w u).2)

theorem check_view {w v : Address → Input α A} (h : View w v) :
    checks A w ↔ checks A v := by
  unfold checks safetyLocal
  apply and_congr
  · simp only [h.root]
  · apply h.all
    rintro u a ⟨eq,next⟩
    simp only [eq,next]

/-- On single-set inputs the typed safety domain has a definition
using just an existential set of run records. -/
theorem restrict_formula : ∃ D, Closed D ∧
    ∀ T, Restricted D T ↔ A.Accepts ((raw ls).decode T) := by
  let c : Codec A.S := ⟨A.states,A.init⟩
  have both := ((raw ls).observed .input).prod (c.observed .choice)
  obtain ⟨F,formula⟩ := both.invariant ((raw ls).symbols.prod c.symbols) (checks A) (check_view A)
  refine ⟨F.close,?_,fun T => ?_⟩
  · intro v
    rintro ⟨diff,occurs⟩
    exact diff (Or.elim occurs (unary_scoped Unary.root false v) (unary_scoped F false v))
  · rw [← safety_iff]
    constructor
    · rintro ⟨X,p⟩
      rw [Unary.closed,formula] at p
      exact ⟨c.decode X,p⟩
    · rintro ⟨q,h⟩
      obtain ⟨X,hx⟩ := c.onto q
      refine ⟨X,?_⟩
      rw [Unary.closed,formula]
      change safetyLocal A ((raw ls).decode T) (c.decode X)
      rwa [hx]

variable (p : List Pilot.Op) (m : Nat)

def Domain (x : Nat) (T : Bits) :=
  Domains.accepts p m x true ((raw (TM.alphabet p m)).decode T)

def Singleton (x : Nat) (T : Bits) :=
  Domains.accepts p m x false ((raw (TM.alphabet p m)).decode T)

def Uniform (F : FO) (x : Nat) :=
  ∃ b, ∀ T, Singleton p m x T → Value F T b

def Dominates (F J : FO) (x : Nat) :=
  ∀ b, ∃ c, ∀ T, Domain p m x T → Value J T b → Value F T c

def Equivalent (F J : FO) (x : Nat) := Dominates p m F J x ∧ Dominates p m J F x

theorem domain_formula (x : Nat) :
    ∃ D, Closed D ∧ ∀ T, Restricted D T ↔ Domain p m x T := by
  obtain ⟨D,cl,eq⟩ := restrict_formula (TM.alphabet p m) (safety (fibers p m x))
  exact ⟨D,cl,fun T => (eq T).trans (Domains.correct p m x true _).symm⟩

theorem singleton_formula (x : Nat) :
    ∃ D, Closed D ∧ ∀ T, Restricted D T ↔ Singleton p m x T := by
  obtain ⟨D,cl,eq⟩ := restrict_formula (TM.alphabet p m) (safety (singles p m x))
  exact ⟨D,cl,fun T => (eq T).trans (Domains.correct p m x false _).symm⟩

theorem uniform (F : FO)
    (hf : ∀ T b, Value F T b ↔ FixedCost ((raw (TM.alphabet p m)).decode T) b) :
    Uniform p m F = Bounded p m := by
  funext x
  apply propext
  apply exists_congr
  intro b
  rw [four_iff]
  constructor
  · intro test t safe
    obtain ⟨T,eq⟩ := (raw (TM.alphabet p m)).onto t
    subst t
    exact (hf ..).mp (test T ((Domains.correct p m x false _).mpr safe))
  · intro test T safe
    exact (hf ..).mpr (test _ ((Domains.correct p m x false _).mp safe))

theorem comparison (F J : FO) (f j : RawCost (TM.Letter p m))
    (hf : ∀ T b, Value F T b ↔ f ((raw (TM.alphabet p m)).decode T) b)
    (hj : ∀ T b, Value J T b ↔ j ((raw (TM.alphabet p m)).decode T) b) (x : Nat) :
    Dominates p m F J x ↔ Comparison (fibers p m x) f j := by
  constructor
  · intro h b
    obtain ⟨c,test⟩ := h b
    refine ⟨c,fun t valid small => ?_⟩
    obtain ⟨T,eq⟩ := (raw (TM.alphabet p m)).onto t
    subst t
    exact (hf ..).mp (test T ((Domains.correct p m x true _).mpr valid) ((hj ..).mpr small))
  · intro h b
    obtain ⟨c,test⟩ := h b
    exact ⟨c,fun T valid small => (hf ..).mpr
      (test _ ((Domains.correct p m x true _).mp valid) ((hj ..).mp small))⟩

theorem closed (H : Unary) : Closed H.close := by
  intro v
  rintro ⟨diff,occurs⟩
  exact diff (Or.elim occurs (unary_scoped Unary.root false v) (unary_scoped H false v))

theorem complete :
    ∃ (p : List Pilot.Op) (m : Nat) (F J : FO), Closed F ∧ Closed J ∧
      (∀ T, ∃ b, Value F T b ∧ Value J T b) ∧
      (∀ x, ∃ D, Closed D ∧ ∀ T, Restricted D T ↔ Domain p m x T) ∧
      (∀ x, ∃ D, Closed D ∧ ∀ T, Restricted D T ↔ Singleton p m x T) ∧
      Complete SigmaOne (Uniform p m F) ∧ ¬ DecidableProblem (Uniform p m F) ∧
      ¬ SigmaOne (fun x => ¬ Uniform p m F x) ∧
      Complete PiTwo (Dominates p m F J) ∧ Complete PiTwo (Equivalent p m F J) ∧
      ¬ DecidableProblem (Dominates p m F J) ∧ ¬ DecidableProblem (Equivalent p m F J) ∧
      ¬ SigmaOne (Dominates p m F J) ∧ ¬ SigmaOne (Equivalent p m F J) := by
  obtain ⟨p,m,finite,one,comp,equiv,a,u,v,neg,notEx,notEq⟩ := binary_complete
  letI := TM.letterEq p m
  obtain ⟨F,J,same⟩ := fixed (TM.alphabet p m) (TM.system p m)
  have f := fun T b => (same T b).1
  have j := fun T b => (same T b).2
  have d : Dominates p m F.close J.close = Compared p m :=
    funext fun x => propext (comparison p m _ _ _ _ f j x)
  have e : Equivalent p m F.close J.close = Both p m :=
    funext fun x => propext (and_congr (comparison p m _ _ _ _ f j x)
      (comparison p m _ _ _ _ j f x))
  refine ⟨p,m,F.close,J.close,closed _,closed _,fun T => ?_,domain_formula p m,singleton_formula p m,?_⟩
  · obtain ⟨b,h,k⟩ := finite ((raw (TM.alphabet p m)).decode T)
    exact ⟨b,(f ..).mpr h,(j ..).mpr k⟩
  · rw [uniform p m _ f,d,e]
    exact ⟨one,a,neg,comp,equiv,u,v,notEx,notEq⟩

end Cost.Machine.Shape.Five.External
