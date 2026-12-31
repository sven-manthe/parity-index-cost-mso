import Cost.EdgeTest

namespace Cost.Prefix.Edge
open Index Index.Factor
open Profile
variable {l m r : Nat} (A : Aut m) (view : Fin m → Fin l)
  (hit : Fin r → Fin m → Prop) [∀ i, DecidablePred (hit i)]

abbrev Arrows (n r : Nat) := Bool → Rel n r
abbrev Input (A : Aut m) (r : Nat) := Fin m × Arrows A.states r

def atPoint (d : Bool) (a b : A.Q) (μ : Mask r) : Reg (fun t : Addr → Input A r =>
    ∀ u, ((t u).2 d).has a μ b = true ↔
      ∃ x, Valid A view hit d a b μ (fun v => ((t v).1,Reg.pin u v)) x) := by
  let left := Reg.somewhere (fun x : Input A r × Bool => x.2 = true ∧ (x.1.2 d).has a μ b = true)
  let right := (check A view hit d a b μ).map (fun x : Input A r × Bool => (x.1.1,x.2))
  refine (Reg.eachPoint (left.equiv right)).congr ?_
  intro t
  apply forall_congr'
  intro u
  simp only [Reg.pin_iff,exists_eq_left]

def Sound (t : InputTree m) (arrows : Addr → Arrows A.states r) :=
  ∀ (δ : Word.Ray) (i : Nat),
    arrows (Odd.pref δ i) (δ i) = edgeRelation A view t hit δ i

def correct : Reg (fun t : Addr → Input A r =>
    Sound A view hit (fun u => (t u).1) (fun u => (t u).2)) := by
  let test := Reg.every Listing.bool (fun d => Reg.every (.fin A.states) (fun a =>
    Reg.every (.fin A.states) (fun b => Reg.every (masks r) (atPoint A view hit d a b))))
  refine test.congr ?_
  intro t
  constructor
  · intro h δ i
    apply rel_ext
    intro a μ b
    exact (h (δ i) a b μ (Odd.pref δ i)).trans (valid_iff A view hit a b μ (fun u => (t u).1) δ i)
  · intro h d a b μ u
    obtain ⟨δ,pref,dir⟩ := covers_address u d
    have e := valid_iff A view hit a b μ (fun u => (t u).1) δ u.length
    rw [← h δ u.length,pref,dir] at e
    exact e.symm

omit [∀ i, DecidablePred (hit i)] in
theorem exists_arrows (t : InputTree m) : ∃ arrows, Sound A view hit t arrows := by
  have ex (u : Addr) (d : Bool) := covers_address u d
  refine ⟨fun u d => edgeRelation A view t hit (ex u d).choose u.length,?_⟩
  intro δ i
  dsimp only
  let η := (ex (Odd.pref δ i) (δ i)).choose
  have h : Odd.pref η (Odd.pref δ i).length = Odd.pref δ i ∧ η (Odd.pref δ i).length = δ i :=
    (ex (Odd.pref δ i) (δ i)).choose_spec
  change edgeRelation A view t hit η (Odd.pref δ i).length = _
  rw [show (Odd.pref δ i).length = i by simp] at h ⊢
  exact edgeRelation_same h.1 h.2

end Cost.Prefix.Edge
