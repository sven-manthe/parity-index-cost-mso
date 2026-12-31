import Index.Pair.FLasso

/-! A winning plan gives a fair path against every fixed table of
replies. For the converse it is enough that a single positional defense
works throughout the losing region. -/
namespace Index.Pair.FiniteGame
variable {F : FiniteGame} {v : F.V}

theorem win_path (win : F.game.win F.game.ongoing v) (r : F.Reply) :
    F.FairPath r v := by
  obtain ⟨P,a,init⟩ := win
  let next := fun z => P.update z (r (P.pos z) (P.play z))
  let s := Nat.rec (motive := fun _ => P.S) a (fun _ z => next z)
  let d := fun i => r (P.pos (s i)) (P.play (s i))
  refine ⟨fun i => P.pos (s i),init,?_,P.inf s d (fun _ h => h) (fun _ => rfl)⟩
  intro i
  exact edge_iff.mpr ⟨P.play (s i),P.legal _,(P.step (s i) (d i) (fun h => h)).symm⟩

theorem win_of_paths (solved : F.game.Solved F.game.ongoing)
    (all : ∀ r, F.FairPath r v) : F.game.win F.game.ongoing v := by
  obtain ⟨D⟩ := solved
  obtain ⟨q,hq,h,fair⟩ := all D.reply
  have move (i : Nat) := edge_iff.mp (h i)
  obtain ⟨u,hu⟩ := Classical.axiomOfChoice move
  apply Classical.byContradiction
  intro no
  rw [← hq] at no
  exact D.inf q u no (fun i => (hu i).1) (fun _ h => h) (fun i => (hu i).2.symm) fair

theorem test_iff (F : FiniteGame) (solved : F.game.Solved F.game.ongoing) (v : F.V) :
    F.test v = true ↔ F.game.win F.game.ongoing v := by
  rw [all_lassos]
  constructor
  · intro h
    apply win_of_paths solved
    intro r
    obtain ⟨x,y,hxy⟩ := h r
    exact path_of_lasso hxy
  · intro win r
    exact lasso_of_path (win_path win r)

end Index.Pair.FiniteGame
