import Cost.MachineFive

/-! Locality of the fixed tests. Besides the root label they only see
which labelled forks (node and its two children) occur somewhere. -/
namespace Cost.Machine.Shape.Five
open Row Row.Binary

variable {α β : Type} {A : Safety α}

abbrev Column {α : Type} (A : Safety α) := Input α A × Choice α × Query × Reply × Bool
abbrev Word {α : Type} (A : Safety α) := Address → Column A

def SameFork (w z : Address → β) (u v : Address) :=
  w u = z v ∧ ∀ d, w (u ++ [d]) = z (v ++ [d])

structure View (w z : Address → β) : Prop where
  root : w [] = z []
  forth : ∀ u, ∃ v, SameFork w z u v
  back : ∀ v, ∃ u, SameFork w z u v

theorem View.all {w z : Address → β} (h : View w z)
    (p q : Address → Prop) (matchAt : ∀ u v, SameFork w z u v → (p u ↔ q v)) :
    (∀ u, p u) ↔ ∀ u, q u := by
  constructor
  · intro test v
    obtain ⟨u,eq⟩ := h.back v
    exact (matchAt _ _ eq).mp (test u)
  · intro test u
    obtain ⟨v,eq⟩ := h.forth u
    exact (matchAt _ _ eq).mpr (test v)

theorem View.some {w z : Address → β} (h : View w z)
    (p q : Address → Prop) (matchAt : ∀ u v, SameFork w z u v → (p u ↔ q v)) :
    (∃ u, p u) ↔ ∃ u, q u := by
  constructor
  · rintro ⟨u,ok⟩
    obtain ⟨v,eq⟩ := h.forth u
    exact ⟨v,(matchAt _ _ eq).mp ok⟩
  · rintro ⟨v,ok⟩
    obtain ⟨u,eq⟩ := h.back v
    exact ⟨u,(matchAt _ _ eq).mpr ok⟩

namespace Word

def raw (w : Word A) (u : Address) := (w u).1.1
def run (w : Word A) (u : Address) := (w u).1.2
def guess (w : Word A) (u : Address) := (w u).2.1
def query (w : Word A) (u : Address) := (w u).2.2.1
def reply (w : Word A) (u : Address) := (w u).2.2.2.1
def counted (w : Word A) (u : Address) := (w u).2.2.2.2 = true

def branch (w : Word A) (u : Address) := (guess w u).1
def D (w : Word A) (u : Address) := (guess w u).2.1
def q (w : Word A) (u : Address) := (guess w u).2.2
def bits (w : Word A) (u : Address) := (query w u).1
noncomputable def R (w : Word A) := table (G := game) (fun u => (query w u).2)

def Safe (w : Word A) := safetyLocal A (raw w) (run w)
def Response [DecidableEq α] (w : Word A) :=
  Clear (raw w) (guess w) (query w) (reply w) (counted w)

variable {w z : Word A} (h : View w z)
include h

theorem safe : Safe w ↔ Safe z := by
  unfold Safe safetyLocal
  apply and_congr
  · simp only [run,h.root]
  · apply h.all
    rintro u v ⟨here,below⟩
    simp only [run,raw,here,below]

theorem path : Path (branch w) ↔ Path (branch z) := by
  unfold Path
  apply and_congr
  · simp only [branch,guess,h.root]
  · apply h.all
    rintro u v ⟨here,below⟩
    simp only [branch,guess,here,below]

theorem suffix (f : Column A → Bool) :
    Suffix (branch w) (fun u => f (w u)) ↔ Suffix (branch z) (fun u => f (z u)) := by
  unfold Suffix
  apply and_congr
  · apply h.some
    rintro u v ⟨here,_⟩
    simp only [here]
  · apply h.all
    rintro u v ⟨here,below⟩
    simp only [branch,guess,here,below]

theorem failure : Failure (raw w) (branch w) (bits w) ↔ Failure (raw z) (branch z) (bits z) := by
  unfold Failure
  apply and_congr (path h)
  apply or_congr
  · apply and_congr (suffix h (fun x => x.2.1.1.2.2))
    apply h.all
    rintro u v ⟨here,_⟩
    simp only [raw,branch,guess,here]
  · apply imp_congr (suffix h (fun x => x.2.2.1.1))
    apply h.some
    rintro u v ⟨here,_⟩
    simp only [raw,bits,query,here]

theorem valid :
    Game.Valid (privateTree (D w)) (R w) ↔ Game.Valid (privateTree (D z)) (R z) := by
  simp only [Game.Valid,Prod.forall]
  apply h.all
  rintro u v ⟨here,_⟩
  simp only [Game.legal,Game.listed,privateTree,D,guess,code,R,table,query,here]

theorem ray : Answer.Ray (reply w) ↔ Answer.Ray (reply z) := by
  unfold Answer.Ray
  apply and_congr
  · simp only [reply,h.root]
  · apply h.all
    rintro u v ⟨here,below⟩
    simp only [reply,here,below]

theorem answer :
    Answer.Local (privateTree (D w)) (R w) start.2 (counted w) (reply w) ↔
      Answer.Local (privateTree (D z)) (R z) start.2 (counted z) (reply z) := by
  unfold Answer.Local
  apply and_congr (ray h)
  apply and_congr (by simp only [reply,h.root])
  apply and_congr (by simp only [reply,h.root])
  apply and_congr
  · apply h.all
    rintro u v ⟨here,below⟩
    simp only [Answer.Link,Game.legal,Game.listed,Game.dest,Game.action,Game.op,Game.Marked,
      privateTree,D,guess,code,R,table,query,reply,counted,here,below,
      Prod.mk.injEq,List.append_cancel_left_eq]
  · apply h.some
    rintro u v ⟨here,_⟩
    simp only [reply,here]

variable [DecidableEq α]

theorem verified : instructions (raw w) (D w) (q w) ↔ instructions (raw z) (D z) (q z) := by
  unfold instructions
  apply and_congr
  · simp only [q,guess,h.root]
  · apply h.all
    rintro u v ⟨here,below⟩
    simp only [q,D,guess,raw,here,below]

theorem response : Response w ↔ Response z :=
  or_congr (failure h) (and_congr (verified h) (imp_congr (valid h) (answer h)))

end Word
end Cost.Machine.Shape.Five
