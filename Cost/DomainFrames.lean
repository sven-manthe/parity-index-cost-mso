import Cost.DomainTag
import Cost.DomainCoding

/-! Realize the actual map of Appendix B from the pair of returns.
The fork at the first return is on the physical arm indicated by swap.
Keep the other arm untouched. -/
namespace Index.Domain.Lower.Split
open Factor Encoding Challenge
variable {l k : Nat} {P : Aut l} {q : P.Q} (C : Split P q) (S : Seeds P q)

private theorem inner {t : Piece P} (h : Reg (tree t)) :
    ∃ v : Stem l, ∀ s, tree (C.pair s t) = fill v (tree s) := by
  obtain ⟨T,eq⟩ := h.filled (C.arm true).stem
  refine ⟨⟨C.label,C.swap,T⟩::(C.arm false).stem,fun s => ?_⟩
  rw [pair,C.render]
  change _ = Layer.fill ⟨C.label,C.swap,T⟩ (fill _ (tree s))
  unfold Layer.fill
  dsimp only
  rw [← eq]
  cases h : C.swap <;> rfl

theorem frame {t : Piece P} (h : Reg (tree t)) :
    ∃ F : Frame l, ∀ s, tree (C.cell t s) = F.plug (fun d => tree (s d)) := by
  obtain ⟨v,e⟩ := C.inner h
  let arm (b : Bool) :=
    if b != C.swap then (C.arm true).stem else (C.arm false).stem ++ v
  refine ⟨⟨[],C.label,C.swap,arm⟩,fun s => ?_⟩
  rw [cell,pair,C.render]
  have app (u : Stem l) (x) : fill u (tree (C.pair x t)) = fill (u++v) (tree x) := by
    rw [e]; simp [fill,List.foldr_append]
  dsimp only [Frame.plug,arm]
  cases sw : C.swap <;> simp [app] <;> rfl

theorem shift (v a) : (C.route v).atNode a = v ++ (C.route []).atNode a := by
  induction a using Labeling.snocInd with
  | nil => simp [Route.atNode,route]
  | snoc a d ih => rw [Route.child,Route.child,ih,List.append_assoc]; rfl

def Padded (z : Option (Fin k)) (s : InputTree k) :=
  ∀ a, z = some a → ∀ u d, s u = a → s (u++[d]) = a

theorem frameMap (c : Context l) (f : Fin k → Nat) (z : Option (Fin k))
    (stop : ∀ a, f a = 0 ↔ z = some a) :
    ∃ (M : Map k l) (Z : Fixed l), M.stop = z.map (fun x => (x,Z)) ∧
      ∀ (s : InputTree k) (E : Code C (f ∘ s) (C.tag S)), Padded z s →
        M.Expands s (c.fill (tree (E.g []))) := by
  obtain ⟨v,hv⟩ := present c
  obtain ⟨F,fr⟩ := Classical.axiomOfChoice (fun a => C.frame (C.tag_reg S (f a)))
  let x := C.tag S 0
  have reg : Reg (tree x) := C.tag_reg S _
  obtain ⟨Z,eq⟩ := C.pair_reg (C.pair_reg reg reg) reg
  let M : Map k l := ⟨v,F,z.map (fun a => (a,Z))⟩
  refine ⟨M,Z,rfl,fun s E pad => ⟨?_,fun u => tree (E.g u),hv _,fun u => ?_⟩⟩
  · intro a t h
    change z.map _ = some (a,t) at h
    obtain ⟨b,hb,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact pad _ hb
  · dsimp only
    rw [E.eq u]
    unfold kids
    simp only [Function.comp_apply]
    by_cases zero : f (s u) = 0
    · simp only [zero,ite_true]
      rw [Map.out,show M.stop = some (s u,Z) by simp [M,(stop _).mp zero]]
      change _ = if s u = s u then Z.tree else _
      rw [ite_eq_left rfl]
      exact eq
    · simp only [ite_eq_right zero]
      rw [fr]
      have ne : z ≠ some (s u) := mt (stop _).mpr zero
      change _ = Map.out ⟨v,F,z.map _⟩ _ _
      cases z with
      | none => rfl
      | some b =>
        have diff : s u ≠ b := fun e => ne (by rw [e])
        simp [Map.out,diff]

end Index.Domain.Lower.Split
