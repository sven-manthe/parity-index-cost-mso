import Cost.MachineMarked

namespace Cost.Machine.Shape.Five.External
open Row Row.Binary

abbrev Bundle (α : Type) := Symbol α × XLetter α × ULetter × Reply × Bool
abbrev Data (α : Type) := Address → Bundle α

variable {α C : Type} [Inhabited α] [DecidableEq α] (M : System α C) (allow : Bool)
  (w : Data α)

def t (u : Address) := (w u).1
def x (u : Address) := (w u).2.1
def query (u : Address) := (w u).2.2.1
def path (u : Address) := (w u).2.2.2.1
def z (u : Address) := (w u).2.2.2.2 = true

def branch (u : Address) := (query w u).2.2.1
def cells (u : Address) := (query w u).2.2.2

def restrict : Word (structural (α := α)) :=
  fun u => ((t w u,(query w u).1),(x w u).2,(query w u).2.1,path w u,(w u).2.2.2.2)

def Condition := Marked M allow (t w) (x w) (query w) (path w) (z w)

variable {w} {v : Data α} (h : View w v)
include h

omit [Inhabited α] [DecidableEq α] in
theorem view : View (restrict w) (restrict v) := by
  refine ⟨?_,fun u => ?_,fun u => ?_⟩
  · simp only [restrict,t,query,x,path,h.root]
  · obtain ⟨a,here,children⟩ := h.forth u
    exact ⟨a,by simp only [SameFork,restrict,t,query,x,path,here,children]; simp⟩
  · obtain ⟨a,here,children⟩ := h.back u
    exact ⟨a,by simp only [SameFork,restrict,t,query,x,path,here,children]; simp⟩

omit [Inhabited α] [DecidableEq α] in
theorem ray : Path (branch w) ↔ Path (branch v) := by
  unfold Path
  apply and_congr
  · simp only [branch,query,h.root]
  · apply h.all
    rintro u a ⟨here,children⟩
    simp only [branch,query,here,children]

omit [Inhabited α] [DecidableEq α] in
theorem region : Regional (t w) (branch w) (cells w) ↔ Regional (t v) (branch v) (cells v) := by
  unfold Regional Suffix
  apply and_congr (ray h)
  apply and_congr
  · apply and_congr
    · apply h.some
      rintro u a ⟨here,_⟩
      simp only [branch,query,here]
    · apply h.all
      rintro u a ⟨here,children⟩
      simp only [branch,query,here,children]
  · apply and_congr (by simp only [cells,query,h.root])
    apply h.all
    rintro u a ⟨here,children⟩
    simp only [t,Boundary,IsCell,cells,branch,query,here,children]

omit [DecidableEq α] in
theorem count :
    CountReply (t w) M (branch w) (cells w) (z w) ↔
      CountReply (t v) M (branch v) (cells v) (z v) := by
  apply imp_congr (region h)
  apply h.all
  rintro u a ⟨here,_⟩
  simp only [t,cells,query,z,IsCell,here]

theorem invariant : Condition M allow w ↔ Condition M allow v := by
  have common := view h
  have first : UsesCount allow (x w) = UsesCount allow (x v) := by
    simp only [UsesCount,x,h.root]
  unfold Condition Marked
  apply imp_congr (Word.safe common)
  rw [first]
  split
  · exact or_congr (Word.failure common) (count M h)
  · exact Word.response common

end Cost.Machine.Shape.Five.External
