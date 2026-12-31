import Cost.BTree

/-! Initial states at the root are handled internally. The output
reads exactly the alphabet of the input machine. -/
namespace Cost.BTree
open Index Index.Factor Multi
variable {l : Nat}

def tag (root : Bool) (x : Fin l) : Fin (l+l) :=
  if root then ⟨x.val,by omega⟩ else ⟨x.val+l,by omega⟩
def untag (x : Fin (l+l)) : Fin l :=
  if h : x.val < l then ⟨x.val,h⟩ else ⟨x.val-l,by omega⟩

@[simp] theorem untag_tag (r : Bool) (x : Fin l) : untag (tag r x) = x := by
  apply Fin.ext
  cases r
  · simp [untag,tag,show ¬ x.val+l < l by omega]
  · simp [untag,tag]

theorem tag_test (r : Bool) (x : Fin l) : decide ((tag r x).val < l) = r := by
  cases r
  · simp [tag]
  · simp [tag]

def flagged (t : InputTree l) : InputTree (l+l) := fun u => tag (u == []) (t u)

def pull (S : STree (l+l)) : STree l where
  Q := Bool × S.Q
  M := S.M
  C := S.C
  states := Listing.bool.prod S.states
  counters := S.counters
  moves := S.moves
  stateEq := by letI := S.stateEq; exact inferInstance
  start := (true,S.start)
  legal q x a := S.legal q.2 (tag q.1 x) a
  next q x a d := (false,S.next q.2 (tag q.1 x) a d)
  priority q x a := S.priority q.2 (tag q.1 x) a
  action q x a := S.action q.2 (tag q.1 x) a

theorem pull_iff (S : STree (l+l)) (t : InputTree l) (k : Nat) :
    (pull S).high t k ↔ S.high (flagged t) k := by
  have eq (ρ : Addr → S.M) (δ : Word.Ray) (i : Nat) : (pull S).rayState t ρ δ i =
      (Odd.pref δ i == [],S.rayState (flagged t) ρ δ i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      erw [STree.rayState,ih,STree.rayState]
      simp [pull,Odd.pref_succ,flagged]
  unfold STree.high
  apply exists_congr
  intro ρ
  apply forall_congr'
  intro δ
  simp only [STree.rayHigh,eq ρ δ]
  rfl

variable (B : BTree l)

def tagged : Multi.Game (l+l) where
  states := B.states
  actions := B.actions
  digits := B.digits
  pairs := B.pairs
  replies := 1
  enabled x := B.game.enabled (untag x)
  offered x := B.game.offered (untag x)
  dir x := B.game.dir (untag x)
  target x := B.game.target (untag x)
  color x := B.game.color (untag x)
  ops x := B.game.ops (untag x)

def starts : B.tagged.Marks := fun x q => decide (x.val < l) && B.initial q

theorem tag_wins (t : InputTree l) (b : Nat) (q : B.Q) :
    B.tagged.Wins (flagged t) b ([],q) ↔ B.game.Wins t b ([],q) := by
  change B.game.Wins (fun u => untag (flagged t u)) b ([],q) ↔ _
  simp only [flagged,untag_tag]

theorem tagged_iff (t : InputTree l) (b : Nat) :
    B.tagged.Low (flagged t) B.starts b ↔ B.low t b := by
  rw [low_iff]
  constructor
  · rintro ⟨⟨u,q⟩,m,h⟩
    simp only [Multi.Game.Marked,starts,flagged,Bool.and_eq_true] at m
    have e : u = [] := beq_iff_eq.mp ((tag_test (u == []) (t u)).symm.trans m.1)
    rw [e] at h
    exact ⟨q,m.2,(B.tag_wins t b q).mp h⟩
  · rintro ⟨q,i,h⟩
    exact ⟨([],q),by simp [Multi.Game.Marked,starts,flagged,tag_test,i],(B.tag_wins t b q).mpr h⟩

def convert := pull (Multi.Game.translate B.starts)
def up := Multi.Game.up B.starts
def down := Multi.Game.lowerBound B.starts

theorem polynomial :
    Poly B.up ∧ Poly B.down ∧
    (∀ b t, B.low t b → ¬ B.convert.high t (B.up b)) ∧
    (∀ k t, ¬ B.convert.high t k → B.low t (B.down k)) := by
  obtain ⟨p,q,u,d⟩ := Multi.Game.polynomial B.starts
  exact ⟨p,q,fun b t h high => u b _ ((B.tagged_iff t b).mpr h) ((pull_iff _ t _).mp high),
    fun k t h => (B.tagged_iff t _).mp (d k _ (fun high => h ((pull_iff _ t k).mpr high)))⟩

theorem bounded (X : InputTree l → Prop) :
    (∃ b, ∀ t, X t → B.low t b) ↔ ∃ k, ∀ t, X t → ¬ B.convert.high t k := by
  obtain ⟨_,_,u,d⟩ := B.polynomial
  exact ⟨fun ⟨b,w⟩ => ⟨B.up b,fun t x => u b t (w t x)⟩,
    fun ⟨k,w⟩ => ⟨B.down k,fun t x => d k t (w t x)⟩⟩

end Cost.BTree
