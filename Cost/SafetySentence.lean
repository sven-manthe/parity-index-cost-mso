import Cost.SafetySyntax

/-! Literal threshold statement with a varying deterministic safety
table and a fixed cost matrix. -/
namespace Cost.Computation.Safety
open Index Index.Factor Syntax
open Machine.Shape (RawCost)
open Machine.Shape.Five (FO)
open Projection (rawInput)

variable {k l : Nat} (a : Bits k → Fin l) (D : Projection.DomainCode.Table l) (F : FO)

def restriction : MSO Empty (k+5) :=
  Blocks.change (domain a D)
    (Sum.elim (fun i => .inr i.succ.succ.succ.succ.succ) Fin.elim0)

def guardedCost : Formula Empty k :=
  .ex (.ex (.all (.ex (.ex (.conj
    (.plain (.disj (.neg (restriction a D)) (matrix a F))) (.size (.inr 0)))))))

theorem guardedCost_iff (b : Nat) (t : Track k) :
    sat (guardedCost a D F) b t ↔ (D.aut.accepts (fun u => a (t u)) → sat (cost a F) b t) := by
  have guard (T X U P Z : Addr → Bool) : (restriction a D).eval
      (Syntax.push (Syntax.push (Syntax.push (Syntax.push (Syntax.push (env t) T) X) U) P) Z) ↔
      D.aut.accepts (fun u => a (t u)) := by
    rw [restriction,Blocks.change_iff,← domain_iff]
    apply iff_of_eq
    congr 1
    funext u i
    cases i with
    | inl v => rfl
    | inr i => exact Fin.elim0 i
  by_cases h : D.aut.accepts (fun u => a (t u))
  · simp only [sat,guardedCost,cost,Formula.eval,MSO.eval,guard,h,not_true,false_or,true_implies]
  · have off : sat (guardedCost a D F) b t := by
      refine ⟨fun _ => false,fun _ => false,fun _ => ⟨fun _ => false,fun _ => false,?_,?_⟩⟩
      · exact Or.inl (fun g => h ((guard ..).mp g))
      · rintro ⟨_,_,g⟩
        exact Bool.false_ne_true (g 0)
    exact iff_of_true off (fun g => False.elim (h g))

def close (k : Nat) (p : Formula Empty k) : Formula.Closed :=
  Blocks.wrap false k (cast (congrArg (Formula Empty) (Nat.zero_add k).symm) p)

theorem close_all (k : Nat) (p : Formula Empty (0+k)) (b : Nat) :
    (Blocks.wrap false k p).eval b Formula.blank ↔ ∀ t, sat p b t := by
  induction k with
  | zero =>
    have e (t : Track 0) : env t = Formula.blank := by
      funext u i
      exact Fin.elim0 (variableIndex i)
    simp [Blocks.wrap,sat,e]
  | succ k ih =>
    rw [Blocks.wrap,ite_eq_right (by decide : false ≠ true),ih]
    simp only [sat,Formula.eval]
    constructor
    · intro h t
      let s : Track (0+k) := fun u i => t u i.succ
      have eq : cons s (fun u => t u 0) = t := by
        funext u i
        cases i using Fin.cases <;> rfl
      have r := h s (fun u => t u 0)
      rwa [← env_cons,eq] at r
    · intro h t y
      rw [← env_cons]
      exact h _

theorem close_iff (b : Nat) (p : Formula Empty k) :
    (close k p).eval b Formula.blank ↔ ∀ t, sat p b t := by
  rw [close,close_all]
  have g (j : Nat) (e : j = k) : (∀ t, sat (cast (congrArg (Formula Empty) e.symm) p) b t) ↔
      ∀ t, sat p b t := by subst j; rfl
  exact g _ (Nat.zero_add k)

def sentence := close k (guardedCost a D F)

theorem sentence_order : Blocks.InOrder [false,true,false,true] (sentence a D F) := by
  have h : Blocks.InOrder [true,false,true] (guardedCost a D F) :=
    ⟨2,_,rfl,1,_,rfl,2,_,rfl,rfl⟩
  refine ⟨k,_,rfl,?_⟩
  have g (j : Nat) (e : j = k) : Blocks.InOrder [true,false,true]
      (cast (congrArg (Formula Empty) e.symm) (guardedCost a D F)) := by subst j; exact h
  exact g _ (Nat.zero_add k)

variable {α : Type} (ls : Listing α) (label : Bits k → Fin (width ls))
    (surj : ∀ j, ∃ v, label v = j)

include surj in
theorem test_letters (P : Trees ls → Prop) :
    (∀ t : Track k, P (fun u => label (t u))) ↔ ∀ s, P s := by
  constructor
  · intro test s
    obtain ⟨t,h⟩ := Classical.axiomOfChoice (fun u => surj (s u))
    exact funext h ▸ test t
  · exact fun test _ => test _

include surj in
theorem sentence_iff {r : RawCost α} (h : represents ls F r)
    (z b : Nat) :
    (sentence label (Projection.DomainCode.decode _ z) F).eval b Formula.blank ↔
      atCap ls r z b := by
  rw [sentence,close_iff]
  simp only [guardedCost_iff,actual ls label h]
  exact test_letters ls label surj (fun t => accepts ls z t → r (rawInput ls t) b)

def compares (p q : Formula Empty k) (z : Nat) :=
  ∀ b, ∃ c, ∀ t, (domain a (Projection.DomainCode.decode _ z)).eval (Formula.env ∘ t) →
    sat q b t → sat p c t

include surj in
theorem compares_iff {r s : RawCost α} {J : FO} (h : represents ls F r) (g : represents ls J s)
    (z : Nat) :
    compares label (cost label F) (cost label J) z ↔ domination ls r s z := by
  apply forall_congr'
  intro b
  apply exists_congr
  intro c
  simp only [domain_iff,actual ls label h,actual ls label g]
  exact test_letters ls label surj
    (fun t => accepts ls z t → s (rawInput ls t) b → r (rawInput ls t) c)

def everywhereAt (J : FO) :=
  ∀ t, ∃ b, sat (cost a F) b t ∧ sat (cost a J) b t

open Machine in
theorem literal_complete :
    ∃ (l : Nat) (F J : FO), 0 < l ∧
      ∀ (k : Nat) (a : Bits k → Fin l), (∀ j, ∃ v, a v = j) →
        everywhereAt a F J ∧
        Complete SigmaOne (fun z => Embed.Finite (sentence a (Projection.DomainCode.decode _ z) F)) ∧
        Complete PiTwo (compares a (cost a F) (cost a J)) ∧
        Complete PiTwo (fun z => compares a (cost a F) (cost a J) z ∧
          compares a (cost a J) (cost a F) z) := by
  obtain ⟨p,m,F,J,_,_,h,g,fin,one,d,both⟩ := complete
  let a := TM.alphabet p m
  refine ⟨_,F,J,nonzero a,fun k f onto => ⟨?_,?_,?_,?_⟩⟩
  · intro t
    obtain ⟨b,v,w⟩ := fin (rawInput a (fun u => f (t u)))
    exact ⟨b,(actual a f h b t).mpr v,(actual a f g b t).mpr w⟩
  · have eq := funext fun z => propext (exists_congr (fun b => sentence_iff F a f onto h z b))
    exact eq.symm ▸ one
  · exact (funext fun z => propext (compares_iff F a f onto h g z)).symm ▸ d
  · have eq := funext fun z => propext (and_congr (compares_iff F a f onto h g z)
      (compares_iff J a f onto g h z))
    exact eq.symm ▸ both

end Cost.Computation.Safety
