import Cost.DomainFair
import Cost.DomainWidthChain

/-! Regular fillings of a return pair can display arbitrarily many
different letters. The two possible markers in the width proof can
be distinguished at a single address. -/
namespace Index.Domain.Lower
open Factor Encoding
variable {l : Nat} {P : Aut l} {q : P.Q}

def Reg (t : InputTree l) := ∃ T : Fixed l, t = T.tree

theorem toReg {t : InputTree l} (h : ∃ n, Generated t n) : Reg t := by
  obtain ⟨n,i,f,g,e⟩ := h
  exact ⟨⟨n,i,f,g⟩,(funext e).symm⟩

theorem Reg.grafted {s t : InputTree l} (a : Fin l) (hs : Reg s) (ht : Reg t) :
    Reg (graft a s t) := by
  obtain ⟨X,rfl⟩ := hs
  obtain ⟨Y,rfl⟩ := ht
  let w := 2+X.size+Y.size
  have closed (Z : Fixed l) (h : Z.size ≤ w+1) : Width.Closed w Z.tree :=
    Width.small_closed _ ⟨Z.gen.start,Z.gen.next,Z.gen.label,fun _ => rfl⟩ h
  have h := Width.combine (t := graft a X.tree Y.tree) (w := w) (by unfold w; omega)
    false (closed X (by unfold w; omega)) (closed Y (by unfold w; omega))
  obtain ⟨n,G,e,_⟩ := h.width
  exact ⟨⟨n,G⟩,e.symm⟩

theorem Reg.filled {s : InputTree l} (h : Reg s) (S : Stem l) : Reg (fill S s) := by
  induction S with
  | nil => exact h
  | cons L S ih =>
    have side : Reg L.side.tree := ⟨_,rfl⟩
    change Reg (L.fill (fill S s))
    unfold Layer.fill
    split; exact Reg.grafted _ side ih; exact Reg.grafted _ ih side

theorem present (c : Context l) : ∃ v : Stem l, ∀ t, c.fill t = fill v t := by
  induction c with
  | hole => exact ⟨[],fun _ => rfl⟩
  | left a c s h ih =>
    obtain ⟨S,rfl⟩ := toReg h
    obtain ⟨v,e⟩ := ih
    exact ⟨⟨a,false,S⟩::v,fun t => by rw [Context.fill,e]; rfl⟩
  | right a s h c ih =>
    obtain ⟨S,rfl⟩ := toReg h
    obtain ⟨v,e⟩ := ih
    exact ⟨⟨a,true,S⟩::v,fun t => by rw [Context.fill,e]; rfl⟩

structure Seeds (P : Aut l) (q : P.Q) where
  x : Piece P
  y : Piece P
  hx : Done P q x
  hy : Done P q y
  rx : Reg (tree x)
  ry : Reg (tree y)
  ne : tree x ≠ tree y

theorem seeds (h : varies P q) : Nonempty (Seeds P q) := by
  obtain ⟨t,s,a,b,ne⟩ := (varies_iff P q).mp h
  obtain ⟨x,X,ok,eq⟩ := filler ((productive_iff P q).mpr ⟨_,a⟩)
  let A := meet (fromState P q) (guidableComplement.build X.gen.aut)
  have spec (u) : A.accepts u ↔ (fromState P q).accepts u ∧ u ≠ X.tree := by
    unfold A
    rw [meet_iff,guidableComplement.correct,X.gen.singleton]
    rfl
  have ex : ∃ u, A.accepts u := by
    by_cases e : t = X.tree
    · exact ⟨s,(spec s).mpr ⟨b,fun f => ne (e.trans f.symm)⟩⟩
    · exact ⟨t,(spec t).mpr ⟨a,e⟩⟩
  obtain ⟨u,n,m,g⟩ := Cost.Prefix.regular_basis A ex
  obtain ⟨⟨r,k⟩,diff⟩ := (spec u).mp m
  exact ⟨⟨x,fun v => (u v,r v),ok,done_iff.mpr k,⟨X,eq⟩,toReg ⟨n,g⟩,
    fun same => diff (same.symm.trans eq)⟩⟩

namespace Split
variable (C : Split P q) (S : Seeds P q)

theorem render (s : Bool → Piece P) : tree (C.join s) =
    graft C.label (fill (C.arm (false != C.swap)).stem (tree (s (false != C.swap))))
      (fill (C.arm (true != C.swap)).stem (tree (s (true != C.swap)))) := by
  rw [← Pipe.display,← Pipe.display]
  funext u; rcases u with _|⟨_|_,u⟩ <;> rfl

theorem pair_reg {s t : Piece P} (hs : Reg (tree s)) (ht : Reg (tree t)) :
    Reg (tree (C.pair s t)) := by
  rw [pair,C.render]
  apply Reg.grafted <;> apply Reg.filled <;> split <;> assumption

def tag : Nat → Piece P
  | 0 => C.pair S.x S.x
  | i+1 => C.pair S.y (tag i)

theorem tag_done (i) : Done P q (C.tag S i) := by
  induction i with
  | zero => exact C.pair_done S.hx S.hx
  | succ i ih => exact C.pair_done S.hy ih

theorem tag_reg (i) : Reg (tree (C.tag S i)) := by
  induction i with
  | zero => exact C.pair_reg S.rx S.rx
  | succ i ih => exact C.pair_reg S.ry ih

theorem tag_inj (i j) (h : tree (C.tag S i) = tree (C.tag S j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j
    · rfl
    · have e := congrArg (fun t => below t (C.path false)) h
      simp only [tree_below,tag,pair,C.recover,ite_false,Bool.false_eq_true] at e
      exact (S.ne e).elim
  | succ i ih =>
    cases j
    · have e := congrArg (fun t => below t (C.path false)) h
      simp only [tree_below,tag,pair,C.recover,ite_false,Bool.false_eq_true] at e
      exact (S.ne e.symm).elim
    · have e := congrArg (fun t => below t (C.path true)) h
      simp only [tree_below,tag,pair,C.recover,ite_true] at e
      exact congrArg Nat.succ (ih _ e)

end Split
end Index.Domain.Lower
