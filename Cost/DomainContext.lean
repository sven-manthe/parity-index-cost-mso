import Cost.DomainStates
import Index.Domain.Test

/-! Regular side trees and finite one-hole contexts for Appendix B.
The context fixes the labels and side trees independently of the tree
inserted at the hole. -/
namespace Index.Domain
open Factor

variable {l : Nat}

def graft {A : Type} (x : A) (s t : Addr → A) : Addr → A
  | [] => x
  | false::u => s u
  | true::u => t u

private theorem pref_tail (d : Word.Ray) (i : Nat) :
    Odd.pref d (i+1) = d 0 :: Odd.pref (fun n => d (n+1)) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Odd.pref_succ,ih,Odd.pref_succ]; rfl

variable (P : Aut l) {q x y : P.Q} {a : Fin l} {s t : InputTree l}

theorem subtree {ρ : P.Assignment} (ok : P.Accepting t ρ) (u : Addr) :
    (fromState P (ρ u)).Accepting (fun v => t (u++v)) (fun v => ρ (u++v)) := by
  refine ⟨⟨decide_eq_true (by simp),?_⟩,(Input.below P (fun _ => false) ok u).2⟩
  intro v
  simpa only [List.append_assoc,fromState] using ok.1.2 (u++v)

theorem at_node {ρ : P.Assignment} (ok : P.Accepting t ρ) (u : Addr) :
    productive P (ρ u) = true :=
  (productive_iff P _).mpr ⟨_,_,subtree P ok u⟩

theorem graft_run {α β : P.Assignment} (step : P.delta a q x y)
    (left : (fromState P x).Accepting s α) (right : (fromState P y).Accepting t β) :
    (fromState P q).Accepting (graft a s t) (graft q α β) := by
  refine ⟨⟨by simp [fromState,graft],?_⟩,?_⟩
  · have hx : α [] = x := of_decide_eq_true left.1.1
    have hy : β [] = y := of_decide_eq_true right.1.1
    rintro (_|⟨_|_,u⟩)
    · exact show P.delta a q (α []) (β []) by rwa [hx,hy]
    · exact left.1.2 u
    · exact right.1.2 u
  · intro d
    let r (i : Nat) := P.priority (graft q α β (Odd.pref d i))
    have h : MaxEven (fun i => r (i+1)) := by
      simp only [r,pref_tail]
      cases d 0
      · exact left.2 _
      · exact right.2 _
    obtain ⟨e,par,often,N,bound⟩ := h
    refine ⟨e,par,?_,N+1,?_⟩
    · intro n
      obtain ⟨i,hi,hit⟩ := often n
      exact ⟨i+1,by omega,hit⟩
    · rintro (_|i) hi
      · omega
      exact bound i (by omega)

theorem graft_accepts (step : P.delta a q x y)
    (left : (fromState P x).accepts s) (right : (fromState P y).accepts t) :
    (fromState P q).accepts (graft a s t) := by
  obtain ⟨_,hl⟩ := left
  obtain ⟨_,hr⟩ := right
  exact ⟨_,graft_run P step hl hr⟩

/-- A side argument carries its regularity witness. -/
inductive Context (l : Nat) where
  | hole
  | left (a : Fin l) (c : Context l) (t : InputTree l) (h : ∃ n, Generated t n)
  | right (a : Fin l) (s : InputTree l) (h : ∃ n, Generated s n) (c : Context l)

namespace Context
def fill : Context l → InputTree l → InputTree l
  | .hole,t => t
  | .left a c s _,t => graft a (c.fill t) s
  | .right a s _ c,t => graft a s (c.fill t)

def address : Context l → Addr
  | .hole => []
  | .left _ c _ _ => false :: c.address
  | .right _ _ _ c => true :: c.address

theorem recover (c : Context l) (t : InputTree l) (u : Addr) :
    c.fill t (c.address ++ u) = t u := by
  induction c <;> simp [fill,address,graft, *]

theorem injective (c : Context l) (h : c.fill s = c.fill t) : s = t := by
  funext u
  rw [← recover c s u,h,recover]
end Context
end Index.Domain
