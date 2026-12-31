import Cost.PilotFinite
import Cost.CutDecision

/-! The cutoff can be chosen using only a size *bound*. The fixed
cap test is then run on the actual sentence. -/
namespace Cost.Computation
open Pilot Pilot.Finite Index Syntax

abbrev positiveOrder := [true,false,true,false]

theorem same_output {X : Type 1} {e : X → Store} {n : Nat} {f : X → Nat}
    (b : Builds e n f) (x y : X) (he : e x = e y) : f x = f y := by
  obtain ⟨m,hm,p,run⟩ := b.machine
  obtain ⟨u,_,l,r,s⟩ := run x
  obtain ⟨v,_,a,g,t⟩ := run y
  have eq : input e n x = input e n y := by funext i; simp [input,he]
  rw [eq] at r
  have h := Machine.Sim.deterministic r g s t
  have same (i : Nat) := congrArg (fun z : Nat × Bank m => z.2 ⟨n,hm⟩ i) h
  have cut (i : Nat) : i < f x ↔ i < f y := by
    have d := same i
    change unary (u n) i = unary (v n) i at d
    rw [l,a] at d
    simpa [unary] using Bool.eq_iff_iff.mp d
  have := cut (f x)
  have := cut (f y)
  omega

abbrev SizeInput := ULift.{1} {z : Nat × Formula.Closed //
  Blocks.InOrder positiveOrder z.2 ∧ Size.weightF z.2 ≤ z.1+2}

/-- One program takes only a natural number d and supplies a cap
sufficient simultaneously for all positive-order sentences of
length at most d, including the sizes of ordinary MSO subformulas. -/
theorem uniform_budget :
    ∃ B : Nat → Nat, Builds (fun x : Nat => fun _ => x) 1 B ∧
      ∀ d (p : Formula.Closed), Blocks.InOrder positiveOrder p →
        (word p).length ≤ d → (Embed.Finite p ↔ p.eval (B d) Formula.blank) := by
  let E (x : SizeInput) (_ : Nat) := x.down.val.1
  let p (x : SizeInput) := x.down.val.2
  have inp : Builds E 1 (fun x => x.down.val.1) := proj (i := 0) (by decide)
  obtain ⟨b,h,g⟩ := Size.positive p (fun x => x.down.property.1)
    ((major inp.succ.succ).mono (fun x => x.down.property.2))
  let ref (d : Nat) : SizeInput := ⟨⟨(d,Formula.plain .bot),
    ⟨0,_,rfl,0,_,rfl,0,_,rfl,0,_,rfl,rfl⟩,by
      change 2 ≤ d+2
      omega⟩⟩
  refine ⟨_,h.pull (d := fun d _ => d) ref (Nat.le_refl _) (by intro _ _ _; rfl),?_⟩
  intro d q order sz
  rw [Size.formula_length] at sz
  let x : SizeInput := ⟨⟨(d,q),order,Nat.le_trans sz (Nat.le_add_right ..)⟩⟩
  rw [same_output h (ref d) x rfl]
  exact g x

theorem budget_machine :
    ∃ B, Machine.Computable B ∧ ∀ d (p : Formula.Closed), Blocks.InOrder positiveOrder p →
      (word p).length ≤ d → (Embed.Finite p ↔ p.eval (B d) Formula.blank) := by
  obtain ⟨B,h,g⟩ := uniform_budget
  exact ⟨B,h.machine,g⟩

/-- An actual decision on arbitrary naturals. Malformed codes and
sentences outside the specified order give output zero. -/
theorem positive_decision {l : List Bool} (sub : l.Sublist positiveOrder) :
    Machine.DecidableProblem (fragment l) := by
  obtain ⟨B,h,g⟩ := uniform_budget
  apply decide1
  intro Y d m z input
  have cap := Projection.DomainCode.compose (fun y => len (z y)) input.len h
  apply ((Grammar.order_program l (constant 0) input).and (cap_test input cap)).congr
  intro x
  constructor
  · rintro ⟨⟨p,order,eq⟩,atB⟩
    rw [← eq,atCap_code] at atB
    exact ⟨p,eq,order,_,atB⟩
  · rintro ⟨p,eq,order,yes⟩
    refine ⟨⟨p,order,eq⟩,p,eq,?_⟩
    exact (g _ p (Blocks.include_order sub p order)
      (by rw [← eq,code,len_ok]; exact Nat.le_refl _)).mp yes

theorem four_blocks : Machine.DecidableProblem (fragment positiveOrder) :=
  positive_decision (List.Sublist.refl _)

theorem three_blocks (a : Bool) : Machine.DecidableProblem (fragment [a,!a,a]) := by
  apply positive_decision
  cases a
  · exact .cons _ (List.Sublist.refl _)
  · exact .cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))

theorem agrees (p : Formula.Closed) :
    fragment positiveOrder (code p) ↔ Blocks.check p = true := by
  rw [Blocks.check_iff]
  exact ⟨fun ⟨q,h,g⟩ => code_inj h ▸ g,fun g => ⟨p,rfl,g⟩⟩

end Cost.Computation
