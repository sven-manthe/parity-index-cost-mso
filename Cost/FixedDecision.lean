import Cost.Syntax

/-! Effective fixed-cap tests for arbitrary alternation, including
the inner implication in domination. -/
namespace Cost.Syntax
open Index Index.Factor
open Cost.Prefix

theorem shrink {p : Addr → Prop} {a b : Nat} (le : a ≤ b) (h : AtLeast b p) : AtLeast a p := by
  obtain ⟨u,i,g⟩ := h
  exact ⟨fun j => u (j.castLE le),fun x y eq => Fin.ext (congrArg (@Fin.val b) (i _ _ eq)),fun j => g _⟩

inductive Formula (V : Type) : Nat → Type where
  | plain {n : Nat} (p : MSO V n) : Formula V n
  | size {n : Nat} (x : Var V n) : Formula V n
  | disj {n : Nat} (p q : Formula V n) : Formula V n
  | conj {n : Nat} (p q : Formula V n) : Formula V n
  | ex {n : Nat} (p : Formula V (n+1)) : Formula V n
  | all {n : Nat} (p : Formula V (n+1)) : Formula V n

namespace Formula
variable {V : Type} {n : Nat}

def eval (b : Nat) : {n : Nat} → Formula V n → (Addr → Env V n) → Prop
  | _,.plain p,t => p.eval t
  | _,.size x,t => ¬ AtLeast (b+1) (fun u => t u x = true)
  | _,.disj p q,t => p.eval b t ∨ q.eval b t
  | _,.conj p q,t => p.eval b t ∧ q.eval b t
  | _,.ex p,t => ∃ X, p.eval b (push t X)
  | _,.all p,t => ∀ X, p.eval b (push t X)

theorem mono (p : Formula V n) {a b : Nat} (le : a ≤ b) (t : Addr → Env V n) :
    p.eval a t → p.eval b t := by
  induction p with
  | plain => exact id
  | size => exact fun no h => no (shrink (Nat.succ_le_succ le) h)
  | disj p q ih jh => exact Or.imp (ih t) (jh t)
  | conj p q ih jh => exact And.imp (ih t) (jh t)
  | ex p ih => exact fun ⟨x,h⟩ => ⟨x,ih _ h⟩
  | all p ih => exact fun h x => ih _ (h x)

def compiler (b : Nat) : {n : Nat} → (p : Formula V n) → {L : Type} → (look : L → Env V n) →
    Reg (fun t => p.eval b (fun u => look (t u)))
  | _,.plain p,_,look => p.compiler look
  | _,.size x,_,look => small (fun z => look z x) b
  | _,.disj p q,_,look => (compiler b p look).or (compiler b q look)
  | _,.conj p q,_,look => (compiler b p look).and (compiler b q look)
  | _,.ex p,L,look => Reg.ex .bool (compiler b p (fun z : L × Bool => extend (look z.1) z.2))
  | _,.all p,L,look => Reg.allLabels .bool (compiler b p (fun z : L × Bool => extend (look z.1) z.2))

abbrev Closed := Formula Empty 0
def blank : Addr → Env Empty 0 := fun _ _ => false

def fixed (p : Closed) (b : Nat) : Bool :=
  inhabitedTree ((p.compiler b (fun _ : Fin 1 => blank [])).code id)

theorem fixed_iff (p : Closed) (b : Nat) : p.fixed b = true ↔ p.eval b blank := by
  rw [fixed,inhabitedTree_iff]
  let r := p.compiler b (fun _ : Fin 1 => blank [])
  exact ⟨fun ⟨t,h⟩ => (r.iff id t).mp h,
    fun h => ⟨fun _ => 0,(r.iff id _).mpr h⟩⟩

def search (p : Closed) (n : Nat) : Bool := (List.range (n+1)).any p.fixed

theorem search_iff (p : Closed) :
    (∃ n, p.search n = true) ↔ ∃ b, p.eval b blank := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨b,_,g⟩ := List.any_eq_true.mp h
    exact ⟨b,(fixed_iff p b).mp g⟩
  · rintro ⟨b,h⟩
    exact ⟨b,List.any_eq_true.mpr ⟨b,List.mem_range.mpr (Nat.lt_succ_self _),(fixed_iff p b).mpr h⟩⟩

def env (s : V → Bool) : Env V 0 := Sum.elim s Fin.elim0

variable (p q : Formula V 0) (xs : Listing V) [DecidableEq V]

def compare (a b : Nat) : Bool :=
  let r := (p.compiler a env).and (q.compiler b env).neg
  !inhabitedTree (r.code (xs.func .bool).read)

theorem compare_iff (a b : Nat) :
    compare p q xs a b = true ↔
      ∀ t : Addr → V → Bool, p.eval a (env ∘ t) → q.eval b (env ∘ t) := by
  let r := (p.compiler a env).and (q.compiler b env).neg
  rw [compare,Bool.not_eq_true',Bool.eq_false_iff ,ne_eq,inhabitedTree_iff]
  constructor
  · intro no t yes
    apply Classical.byContradiction
    intro bad
    obtain ⟨s,h⟩ := Classical.axiomOfChoice (fun u => (xs.func .bool).onto (t u))
    exact no ⟨s,(r.iff _ _).mpr (by simp only [h]; exact ⟨yes,bad⟩)⟩
  · rintro h ⟨t,w⟩
    have e := (r.iff _ _).mp w
    exact e.2 (h _ e.1)

theorem domination :
    (∀ a, ∃ b, compare p q xs a b = true) ↔
      ∀ a, ∃ b, ∀ t : Addr → V → Bool, p.eval a (env ∘ t) → q.eval b (env ∘ t) := by
  simp only [compare_iff]

end Formula
end Cost.Syntax
