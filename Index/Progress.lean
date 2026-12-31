import Index.Path
import Index.Records

/-! Composition of the path arguments. Index.FreshPath constructs the
selector and Index.Assembly supplies the certificate for actual plays. -/
namespace Index.Selection
open Round

variable {K d h j v : Nat} {raw : Nat → Nat} {f : Nat → Action}
  {hit faithful : Nat → Prop}

def shift (x : Nat → α) (n i : Nat) := x (n+i)

/-- Conditions to check on a routed path, using absolute time in the
original path. One layer costs h of margin. Passing to the side copy
can skip a layer. In a closed copy the offset starts once the greatest
index has stabilized. The points where we invoke recursion are conditional
on the path actually remaining in one uninterrupted smaller procedure.
No assumption is made about finiteness of diversions or restarts. -/
def Layers (K d h : Nat) (raw : Nat → Nat) (f : Nat → Action)
    (hit faithful : Nat → Prop) : Nat → Prop
  | 0 => False
  | j+1 =>
    Layers K d h raw f hit faithful j ∨
    (∃ (n : Nat) (restart : Nat → Prop),
      (∀ i, innerAt K (j*h) d (shift f n) (shift raw n) i) ∧
      (∀ i, restart i → ¬ Routes K (j*h+h) d (shift raw n (i+1))
        (candidate K (shift f n) (shift raw n) i)) ∧
      (Eventually (fun i => ¬restart i) → Layers K d h raw f hit faithful j)) ∨
    (∃ (n c : Nat) (old : Nat → Prop),
      ClosedRules K (j*h) d h c (shift f n) (shift raw n) (shift hit n) old ∧
      (∀ i, old i → old (i+1) → ¬hit (n+i) → faithful (n+i)) ∧
      (Eventually (fun i => ¬old i) → Layers K d h raw f hit faithful j))

theorem Layers.progress (layers : Layers K d h raw f hit faithful j)
    (s : StreamSafe d h f hit) (room : v+v < K) (le : j*h ≤ v)
    (fin : ∀ i, ∃ B, Ceiling K v d (raw i) B) :
    Eventually (fun i => ¬hit i ∧ faithful i) := by
  induction j with
  | zero => exact False.elim layers
  | succ j ih =>
    rw [Nat.succ_mul] at le
    have lower := fun h' => ih h' (by omega)
    have small (n i : Nat) : ∃ B, Ceiling K (j*h+h) d (shift raw n i) B :=
      finite_weaken le (fin _)
    rw [Layers] at layers
    rcases layers with side | ⟨n,restart,inner,strict,next⟩ | ⟨n,c,old,rules,keep,next⟩
    · exact lower side
    · exact lower (next (main_stable (s.tail n) (by omega) (fun _ => small n) inner strict))
    · rcases rules.dichotomy (s.tail n) (by omega) (fun _ => small n) with out | ⟨m,hm⟩
      · exact lower (next out)
      refine ⟨n+m,fun i hi => ?_⟩
      obtain ⟨a,rfl⟩ : ∃ a, i = n+a := ⟨i-n,by omega⟩
      obtain ⟨ho,quiet,_⟩ := hm a (by omega)
      exact ⟨quiet,keep a ho (hm (a+1) (by omega)).1 quiet⟩

/-- An actual infinite play from an initialized slot. The count hypotheses
are supplied entirely by the factor objective. Faithfulness already
includes preservation of the index across the extension and the route. -/
theorem play_tail {G : Factor.Game} {t : Factor.Tree G} {π : Nat → Factor.Step G}
    (even : (G.lo + G.width) % 2 = 0) (digits : G.colors / 2 ≤ d)
    (safe : ∀ n, Factor.Safe t h ((List.range n).map π))
    (room : v+h+v < K) (le : j*h ≤ v) (init : Routes K v d 0 (raw 0))
    (ok : ∀ i, innerAt K v d (Block.stream t π) raw i)
    (layers : Layers K d h raw (Block.stream t π) (Block.atHit π) faithful j) :
    (∀ i, candidate K (Block.stream t π) raw i < K^d) ∧
    Eventually (fun i => ¬Block.atHit π i ∧ faithful i) := by
  have s := Block.stream_safe t π digits even safe
  have bounded := s.no_overflow room init ok
  exact ⟨fun i => (bounded i).2,layers.progress s (by omega) le (fun i => (bounded i).1)⟩

/-- The suffix used against a lower table must start with its prescribed
memory. A stabilization point alone would not ensure this. The policy
passes on the returned memory for every exact blank staying in the same
section, regardless of slot changes. -/
theorem last_initialization {σ M : Type} (sectionId : Nat → σ)
    (memory initial returned : Nat → M)
    (stable : Eventually (fun i => ¬hit i ∧ faithful i))
    (preserve : ∀ i, faithful i → sectionId (i+1) = sectionId i)
    (start : memory 0 = initial 0)
    (policy : ∀ i, let keep := ¬hit i ∧ faithful i
                   (keep → memory (i+1) = returned i) ∧
                   (¬keep → memory (i+1) = initial (i+1))) :
    ∃ n, memory n = initial n ∧ ∀ i ≥ n, ¬hit i ∧ faithful i ∧
      sectionId i = sectionId n ∧ memory (i+1) = returned i := by
  let keep := fun i => ¬hit i ∧ faithful i
  obtain ⟨n,hn,first⟩ := least_nat (show Eventually keep from stable)
  refine ⟨n,?_,fun i hi => ⟨(hn i hi).1,(hn i hi).2,?_,(policy i).1 (hn i hi)⟩⟩
  · cases n with
    | zero => exact start
    | succ n =>
      apply (policy n).2
      intro hk
      have := first n (by
        intro j hj
        by_cases eq : j = n
        · rwa [eq]
        exact hn j (by omega))
      omega
  · induction hi with
    | refl => rfl
    | step h ih => exact (preserve _ (hn _ h).2).trans ih
end Index.Selection
