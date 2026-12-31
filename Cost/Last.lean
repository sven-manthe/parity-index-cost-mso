import Cost.Matrix
import Cost.PaintVerifier
import Cost.PrefixProduct

/-! Compile a matrix in clause normal form with one universal
block of private labels. A satisfying assignment for the regular
part is not required when a size disjunct holds. -/
namespace Cost.Syntax
open Index Index.Factor
open Cost.Prefix

abbrev Factory := ∀ {l m r : Nat} (A : Aut m) (view : Fin m → Fin l) (lift : Fin l → Fin m)
  (hit : Fin r → Fin m → Prop) [∀ i, DecidablePred (hit i)], WitnessTest A view lift hit

namespace Last
variable {l : Nat} {U V : Type} [DecidableEq U]
  (us : Listing U) (blank : U) (look : Fin l → U → V → Bool)

def alphabet (l : Nat) := (Listing.fin l).prod us

def view (a : (alphabet us l).Id) := ((alphabet us l).read a).1

def lift (a : Fin l) := (alphabet us l).code (a,blank)

def read (a : (alphabet us l).Id) :=
  let p := (alphabet us l).read a
  look p.1 p.2

def values (t : InputTree l) (x : Addr → U) (u : Addr) := look (t u) (x u)

variable (c : Clause V)

def bad := (c.ordinary.compiler (Formula.env ∘ read us look)).neg.code id

def hit (i : Fin c.tests.length) (a : (alphabet us l).Id) :=
  read us look a (c.tests.get i) = true

omit [DecidableEq U] in
theorem bad_iff (s : InputTree (alphabet us l).elems.length) :
    (bad us look c).accepts s ↔ ¬ c.ordinary.eval (Formula.env ∘ (read us look ∘ s)) :=
  (c.ordinary.compiler (Formula.env ∘ read us look)).neg.iff id s

def Good (t : InputTree l) (b : Nat) := ∀ x, c.holds b (values look t x)

theorem good_iff (t : InputTree l) (b : Nat) :
    Good look c t b ↔ ¬ Counterexample (bad us look c) (view us)
      (lift us blank ∘ t) (hit us look c) (b+1) := by
  constructor
  · rintro h ⟨s,q,same,acc,large⟩
    let x u := ((alphabet us l).read (s u)).2
    have eq : values look t x = read us look ∘ s := by
      funext u
      have e : t u = ((alphabet us l).read (s u)).1 := by
        simpa [view,lift] using same u
      simp only [values,e,x,Function.comp_apply,read]
    apply (c.failure b _).mpr _ (h x)
    rw [eq]
    exact ⟨(bad_iff us look c s).mp ⟨q,acc⟩,large⟩
  · intro no x
    apply Classical.byContradiction
    intro fail
    let s (u : Addr) := (alphabet us l).code (t u,x u)
    have eq : values look t x = read us look ∘ s := by
      funext u
      simp [values,s,read]
    have h := (c.failure b _).mp fail
    rw [eq] at h
    obtain ⟨q,acc⟩ := (bad_iff us look c s).mpr h.1
    exact no ⟨s,q,by intro u; simp [s,lift,view],acc,h.2⟩

variable (build : Factory)

def verifier : ClauseVerifier (bad us look c) (view us) (lift us blank) (hit us look c) :=
  letI : ∀ i, DecidablePred (hit us look c i) := fun i a => by unfold hit; infer_instance
  (build _ _ _ _).verifier

def comparison : ClauseComparison l where
  machine := BMonitor.machine (verifier us blank look c build).ordinary
  holds := Good look c
  correction b := clauseBound (bad us look c)
    (colors (bad us look c) (hit us look c)) c.tests.length (b+1)
  monotone _ _ _ le h x := c.mono le _ (h x)
  correction_mono _ _ le := clauseBound_mono _ (Nat.succ_le_succ le)
  exact_to_low t b h := ((verifier us blank look c build).comparison _ _ _ _ t b).1
    ((good_iff us blank look c t b).mp h)
  low_to_corrected t b h := (good_iff us blank look c t _).mpr
    (((verifier us blank look c build).comparison _ _ _ _ t b).2 h)

variable (p : Matrix V)

def compile := ClauseComparison.conjunction (p.cnf.map (fun d => comparison us blank look d build))

theorem compile_iff (t : InputTree l) (b : Nat) :
    (compile us blank look build p).holds t b ↔ ∀ x, p.eval b (values look t x) := by
  constructor
  · intro all x
    apply (p.cnf_iff b _).mp
    intro d hd
    exact all _ (List.mem_map_of_mem hd) x
  · intro h D mem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    exact fun x => (p.cnf_iff b _).mpr (h x) d hd

end Last
end Cost.Syntax
