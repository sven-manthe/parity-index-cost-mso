import Cost.LiftTree

/-! Polynomial corrections, including the cost of the old word
conversion. All degrees depend only on finite transition tables. -/
namespace Cost
open Index Index.Round Index.Sharp

inductive Poly : (Nat → Nat) → Prop
  | const (a : Nat) : Poly (fun _ => a)
  | var : Poly (fun x => x)
  | add {f g} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g} : Poly f → Poly g → Poly (fun x => f x * g x)

namespace Poly
variable {f : Nat → Nat}
theorem mono (hf : Poly f) {i j : Nat} (le : i ≤ j) : f i ≤ f j := by
  induction hf with
  | const => exact Nat.le_refl _
  | var => exact le
  | add _ _ h g => exact Nat.add_le_add h g
  | mul _ _ h g => exact Nat.mul_le_mul h g

theorem pow (hf : Poly f) (n : Nat) : Poly (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [Nat.pow_zero]; exact .const 1
  | succ n ih => simp only [Nat.pow_succ]; exact ih.mul hf

theorem sum (hf : Poly f) (n : Nat) : Poly (fun x => Counter.series (f x) n) := by
  induction n with
  | zero => exact .const 0
  | succ n ih => exact ih.add (hf.pow (n+1))

theorem span (hf : Poly f) (n : Nat) : Poly (fun k => spanBound k (f k) n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact (ih.add ((var.add (.const 2)).mul ih)).add ih

variable {X : Type} (A : Alg X)
theorem uniform (hf : Poly f) : Poly (fun k => uniformBound A k (f k)) := hf.span _

theorem engine (n : Nat) : ∀ {g : Nat → Nat}, Poly g → Poly (fun k => Engine.budget A k n (g k)) := by
  induction n with
  | zero => exact fun _ => .const 0
  | succ n ih =>
    intro g hg
    have hu := hg.uniform A
    exact (ih (hu.add hg)).add hu

theorem threshold {l : Nat} {T : WordTable l} (M : Model T) : Poly M.threshold :=
  (const 3).mul (engine M.alg _ (const 1))

end Poly

namespace Multi.Game
variable {l : Nat} {G : Game l} {t : InputTree l} {p : G.P} {b k : Nat}

theorem Wins.mono (h : G.Wins t b p) (le : b ≤ k) : G.Wins t k p := by
  obtain ⟨P,x,init⟩ := h
  exact ⟨⟨P.S,P.pos,P.play,P.update,fun s => ⟨fun c => Nat.le_trans ((P.legal s).1 c) le,
    (P.legal s).2⟩,P.done,P.step,P.inf⟩,x,init⟩

theorem Cheap.mono {T : G.Table} (h : G.Cheap t T p b) (le : b ≤ k) : G.Cheap t T p k := by
  obtain ⟨r,i,good⟩ := h
  refine ⟨r,i,?_⟩
  rcases good with ⟨n,e,w,u⟩|⟨w,e,u⟩
  · exact .inl ⟨n,e,w,fun i hi c => Nat.le_trans (u i hi c) le⟩
  · exact .inr ⟨w,e,fun i c => Nat.le_trans (u i c) le⟩

theorem spoil (G : Game l) (t : InputTree l) (h : Nat) :
    ∃ T : G.Table, G.Valid t T ∧ ∀ p : G.P, ¬G.Wins t (G.cost (max 1 h)) p → ¬G.Cheap t T p h := by
  obtain ⟨T,ok,s⟩ := G.simultaneous t (max 1 h)
  exact ⟨T,ok,fun p n c => s p n (c.mono (Nat.le_max_right _ _))⟩

variable (mark : G.Marks)
def lowerBound (k : Nat) := Counter.series (G.base ((model (tab mark)).threshold k)) G.digits

theorem up_poly : Poly (up mark) := by
  change Poly (fun b => B.bound (tab mark) b)
  simp only [B.bound,B.colors,Listing.prod_len,Listing.arr_len,Listing.bool_len,Listing.fin_len]
  exact (Poly.const _).mul (((Poly.var.add (.const 1)).pow _).mul (.const _))

theorem lower_poly : Poly (lowerBound mark) := by
  have v := Poly.threshold (model (tab mark))
  have m := (Poly.const ((G.total+G.levels-1)*2)).mul v
  exact ((((Poly.const 2).mul m).add v).add (.const 2)).sum _

/-- B-to-S, with both nondecreasing polynomials and arbitrary marks. -/
theorem polynomial :
    Poly (up mark) ∧ Poly (lowerBound mark) ∧
    (∀ b t, G.Low t mark b → ¬ (translate mark).high t (up mark b)) ∧
    (∀ k t, ¬ (translate mark).high t k → G.Low t mark (lowerBound mark k)) := by
  refine ⟨up_poly mark,lower_poly mark,(bounds mark).1,?_⟩
  intro k t low
  obtain ⟨p,m,w⟩ := (bounds mark).2 k t low
  exact ⟨p,m,w.mono (Nat.sub_le _ 1)⟩

end Multi.Game
end Cost
