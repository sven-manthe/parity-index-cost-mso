import Index.CompileB
import Index.EmitWord
import Index.TreeCost

/-! The word theorem is used on the complete decorated alphabet,
including letters whose row will later be filtered out at a node. -/
namespace Index.Factor.Word
variable {G : Game} {m : Nat}

private theorem symbol_eq (s t : Symbol G m) :
    (s.letter = t.letter ∧ (∀ q, s.marked q = t.marked q) ∧
      (∀ q i u k, s.row q i (u,k) = t.row q i (u,k)) ∧ s.dir = t.dir) ↔ s = t := by
  constructor
  · intro h
    have marks := funext h.2.1
    have rows : s.row = t.row := by
      funext q i a
      exact h.2.2.1 q i a.1 a.2
    cases s; cases t
    exact (Symbol.mk.injEq ..).mpr ⟨h.1,marks,rows,h.2.2.2⟩
  · rintro rfl; simp

instance symbolDecidable : DecidableEq (Symbol G m) :=
  fun s t => decidable_of_iff _ (symbol_eq s t)

def letters (G : Game) (m : Nat) : Listing (Symbol G m) := ⟨symbols G m,mem_symbols⟩

def tester (G : Game) (i : Fin m) : BWord (Symbol G m) := (machine G i).compile G

theorem tester_iff (s : Input G m) (i : Fin m) (h : Nat) :
    (tester G i).low s h ↔ search s i h :=
  ((machine G i).compile_iff s G h).trans (machine_iff s i h)

def translated (W : WordConversion) (G : Game) (i : Fin m) :=
  W.convert (letters G m) (tester G i)

/-- The existence of a suitable correction or resolver need not be
decidable. The only required output is the finite translated machine. -/
theorem translated_spec (W : WordConversion) (G : Game) (i : Fin m) :
    Cost.Equivalent (translated W G i).high i := by
  obtain ⟨⟨up,down⟩,hd⟩ := W.correct (letters G m) (tester G i)
  constructor
  · intro k
    obtain ⟨b,good⟩ := down k
    exact ⟨b,fun s no => Classical.byContradiction (fun bad =>
      no ((tester_iff s i b).mp (good s bad)))⟩
  · intro b
    obtain ⟨k,good⟩ := up b
    exact ⟨k,fun s out high low => good s ((tester_iff s i b).mpr low) ⟨out,high⟩⟩
  · exact hd

end Index.Factor.Word
