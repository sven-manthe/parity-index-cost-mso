import Cost.Convert

/-! Rooted alternating B-parity machines in disjunctive normal form.
An enabled move is a disjunct. Its listed replies are precisely its atoms.
The empty disjunction loses and the empty conjunction wins, provided
the preceding prefix respects the bound. -/
namespace Cost
open Index Index.Factor

structure AlternatingB (l : Nat) where
  game : Multi.Game l
  root : game.Q

namespace AlternatingB
variable {l : Nat} (A : AlternatingB l)

def low (t : InputTree l) (b : Nat) := A.game.Wins t b ([],A.root)

open BTree in
def tagged : Multi.Game (l+l) where
  states := A.game.states
  actions := A.game.actions
  digits := A.game.digits
  pairs := A.game.pairs
  replies := A.game.replies
  enabled x := A.game.enabled (untag x)
  offered x := A.game.offered (untag x)
  dir x := A.game.dir (untag x)
  target x := A.game.target (untag x)
  color x := A.game.color (untag x)
  ops x := A.game.ops (untag x)

def starts : A.tagged.Marks := fun x q => decide (x.val < l) && decide (q.val = A.root.val)

theorem tagged_iff (t : InputTree l) (b : Nat) :
    A.tagged.Low (BTree.flagged t) A.starts b ↔ A.low t b := by
  have eq : A.tagged.Wins (BTree.flagged t) b ([],A.root) ↔ A.low t b := by
    change A.game.Wins (fun u => BTree.untag (BTree.flagged t u)) b ([],A.root) ↔ _
    simp only [BTree.flagged,BTree.untag_tag,low]
  constructor
  · rintro ⟨⟨u,q⟩,m,h⟩
    simp only [Multi.Game.Marked,starts,BTree.flagged,Bool.and_eq_true,decide_eq_true_eq] at m
    have e : u = [] := beq_iff_eq.mp ((BTree.tag_test (u == []) (t u)).symm.trans
      m.1)
    rw [e,show q = (A.root : A.tagged.Q) from Fin.ext m.2] at h
    exact eq.mp h
  · intro h
    refine ⟨([],A.root),?_,eq.mpr h⟩
    simp [Multi.Game.Marked,starts,BTree.flagged,BTree.tag_test]

def convert := BTree.pull (Multi.Game.translate A.starts)
def up := Multi.Game.up A.starts
def down := Multi.Game.lowerBound A.starts

theorem polynomial :
    Poly A.up ∧ Poly A.down ∧
    (∀ b t, A.low t b → ¬ A.convert.high t (A.up b)) ∧
    (∀ k t, ¬ A.convert.high t k → A.low t (A.down k)) := by
  obtain ⟨p,q,u,d⟩ := Multi.Game.polynomial A.starts
  exact ⟨p,q,fun b t h high => u b _ ((A.tagged_iff t b).mpr h) ((BTree.pull_iff _ t _).mp high),
    fun k t h => (A.tagged_iff t _).mp (d k _ (fun high => h ((BTree.pull_iff _ t k).mpr high)))⟩

end AlternatingB
end Cost
