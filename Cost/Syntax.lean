import Cost.Points
import Cost.PrefixScores

/-! Scoped set syntax. Individual nodes can be bound as singleton
sets. On singletons, subset is equality and child is the indicated
successor relation. The only negations in a cost matrix occur
inside ordinary MSO. -/
namespace Cost.Syntax
open Index Index.Factor
open Cost.Prefix

abbrev Var (V : Type) (n : Nat) := V ⊕ Fin n
abbrev Env (V : Type) (n : Nat) := Var V n → Bool

variable {V L : Type} {n : Nat}

def extend (x : Env V n) (b : Bool) : Env V (n+1)
  | .inl v => x (.inl v)
  | .inr i => Fin.cases b (fun j => x (.inr j)) i

def push (t : Addr → Env V n) (X : Addr → Bool) : Addr → Env V (n+1) :=
  fun u => extend (t u) (X u)

inductive MSO (V : Type) : Nat → Type where
  | bot {n : Nat} : MSO V n
  | root {n : Nat} (x : Var V n) : MSO V n
  | singleton {n : Nat} (x : Var V n) : MSO V n
  | subset {n : Nat} (x y : Var V n) : MSO V n
  | child {n : Nat} (x : Var V n) (d : Bool) (y : Var V n) : MSO V n
  | neg {n : Nat} (p : MSO V n) : MSO V n
  | disj {n : Nat} (p q : MSO V n) : MSO V n
  | conj {n : Nat} (p q : MSO V n) : MSO V n
  | ex {n : Nat} (p : MSO V (n+1)) : MSO V n

namespace MSO

def eval : {n : Nat} → MSO V n → (Addr → Env V n) → Prop
  | _,.bot,_ => False
  | _,.root x,t => t [] x = true
  | _,.singleton x,t => ∃ a : Addr, ∀ u, t u x = true ↔ u = a
  | _,.subset x y,t => ∀ u, t u x = true → t u y = true
  | _,.child x d y,t => ∀ u, t u x = true → t (u++[d]) y = true
  | _,.neg p,t => ¬ p.eval t
  | _,.disj p q,t => p.eval t ∨ q.eval t
  | _,.conj p q,t => p.eval t ∧ q.eval t
  | _,.ex p,t => ∃ X, p.eval (push t X)

def compiler : {n : Nat} → (p : MSO V n) → {L : Type} → (look : L → Env V n) →
    Reg (fun t => p.eval (fun u => look (t u)))
  | _,.bot,_,_ => (Reg.top (fun _ => False))
  | _,.root x,_,look => Reg.top (fun z => look z x = true)
  | _,.singleton x,_,look => (Reg.one (fun z => look z x)).congr (by
      intro t
      simp only [eval]
      apply exists_congr
      intro a
      exact ⟨fun h u => by rw [congrFun h u,Reg.pin_iff],
        fun h => funext (fun u => Bool.eq_iff_iff.mpr ((h u).trans Reg.pin_iff.symm))⟩)
  | _,.subset x y,_,look => Reg.all (fun z => look z x = true → look z y = true)
  | _,.child x d y,_,look => (Reg.edge (fun a e b => d = e → look a x = true → look b y = true)).congr
      (fun _ => ⟨fun h u => h u d rfl,fun h u _ eq => eq ▸ h u⟩)
  | _,.neg p,_,look => (compiler p look).neg
  | _,.disj p q,_,look => (compiler p look).or (compiler q look)
  | _,.conj p q,_,look => (compiler p look).and (compiler q look)
  | _,.ex p,L,look => Reg.ex .bool (compiler p (fun z : L × Bool => extend (look z.1) z.2))

end MSO

def large (p : L → Bool) (k : Nat) :
    Reg (fun t => AtLeast k (fun u => p (t u) = true)) := by
  let withOne := Reg.every (.fin k) (fun i =>
    (Reg.one (fun z : L × (Fin k → Bool) => z.2 i)).and
      (Reg.all (fun z => z.2 i = true → p z.1 = true)))
  let sep := Reg.all (fun z : L × (Fin k → Bool) =>
    ∀ i j, z.2 i = true → z.2 j = true → i = j)
  refine (Reg.ex (.arr k .bool) (withOne.and sep)).congr ?_
  intro t
  constructor
  · rintro ⟨x,h,g⟩
    obtain ⟨u,hu⟩ := Classical.axiomOfChoice (fun i => (h i).1)
    have eq (i v) : x v i = true ↔ v = u i := by
      have e : x v i = Reg.pin (u i) v := congrFun (hu i) v
      rw [e,Reg.pin_iff]
    exact ⟨u,fun i j he => g (u i) i j ((eq i _).mpr rfl) ((eq j _).mpr he),
      fun i => (h i).2 (u i) ((eq i _).mpr rfl)⟩
  · rintro ⟨u,inj,yes⟩
    refine ⟨fun v i => Reg.pin (u i) v,fun i => ⟨⟨u i,rfl⟩,?_⟩,?_⟩
    · intro v here
      have e : v = u i := Reg.pin_iff.mp here
      subst v; exact yes i
    · intro v i j x y
      exact inj i j ((Reg.pin_iff.mp x).symm.trans (Reg.pin_iff.mp y))

def small (p : L → Bool) (k : Nat) :=
  (large p (k+1)).neg

end Cost.Syntax
