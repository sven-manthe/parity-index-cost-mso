import Index.Handoff
import Index.Induction

/-! The even-maximum step. Recover an actual selector trace and use
the lower table on its last initialized suffix. -/
namespace Index.HitGame.Section.Network
open Factor Factor.Optimized Selection Ranks Classical
noncomputable section

variable {G : Game} {K d h b m : Nat} {t : Tree G} (N : Network t b h m K d)

theorem spoils (p : Pos G) (bad : ¬EveWins t p b) :
    Spoils t N.table (N.init p) p h := by
  apply (N.replay p bad).spoils N.digits N.even N.room
  intro π μ first initial edges live finite update safe
  let addr := fun i => (π i).1.1
  let x := fun i => N.node (π i).1 (μ i)
  let c := fun i => (x i).cfg
  let mem := fun i => N.mem (π i).1 (μ i)
  have st (i : Nat) := N.handoff (edges i) (live i) (finite i)
  let y (i : Nat) := choose (st i)
  let out (i : Nat) := choose (choose_spec (st i))
  have H (i : Nat) : N.Handoff (π i).1 (μ i) (π i).2.1 (π i).2.2 (π (i+1)).1
      (μ (i+1)) (y i) (out i) := choose_spec (choose_spec (st i))
  have hit (i : Nat) : Block.atHit π i ↔ top (π i).2.1 := by
    simp [Block.atHit,Block.topHit,target,top]
  let z : Path (arena t b K d h) := {
    node := x
    incoming := y
    action := Block.stream t π
    hit := Block.atHit π
    parent := fun i => (H i).parent
    update := fun i => (H i).raw.trans (update i)
    blank := fun i quiet => congrArg Fin.val ((H i).blank (fun ht => quiet ((hit i).mpr ht))).1
    later := fun i ht => (H i).later ((hit i).mp ht) }
  have shift (i : Nat) : N.layout.prev (addr (i+1)) = N.layout.pool (addr i) := by
    unfold addr
    rw [← (edges i).dest]
    exact N.layout.prev_child _ _
  have track : Arena.Track z ((arena t b K d h).selector (count G))
      (count G) 0 (fun i => N.layout.pool (addr i))
      (fun i => N.layout.inputs (addr (i+1))) := by
    refine ⟨fun _ _ => N.layout.width _,fun _ _ => N.layout.covered _,
      fun _ _ _ hy => hy.1.2.2,fun i _ => (H i).input,?_,?_⟩
    · intro i _
      rw [← shift i]
      rfl
    · intro i _
      rw [← shift i]
      exact (H i).dest
  have stamp (u v : Occ G K d) :
      (arena t b K d h).stamp u = (arena t b K d h).stamp v ↔
      idOf t b u.cfg = idOf t b v.cfg := by
    change (_,u.cfg.raw.val) = (_,v.cfg.raw.val) ↔ _
    simp only [idOf,Prod.mk.injEq,Fin.ext_iff]
  have preserves (i : Nat) (ok : z.faithful i) : idOf t b (c (i+1)) = idOf t b (c i) :=
    (stamp _ _).mp ok.2
  have faith (i : Nat) : z.faithful i ↔ N.exactAt (π (i+1)).1 (y i) ∧
      idOf t b (N.send (π (i+1)).1 (y i)).cfg = idOf t b (c i) := by
    unfold Path.faithful
    rw [stamp (z.node (i+1)) (z.node i)]
    change (arena t b K d h).stamp (y i) =
      (arena t b K d h).stamp (N.node (π (i+1)).1 (μ (i+1))) ∧
      idOf t b (N.node (π (i+1)).1 (μ (i+1))).cfg = idOf t b (c i) ↔ _
    rw [(H i).dest]
    rfl
  have pos (i : Nat) : (π i).1 = (c i).pos := (live i).2.symm
  have spec := (arena t b K d h).selector_spec (count G)
  refine N.lower.reject_path (c := c) (π := π) (mem := mem)
    (returned := out) (faithful := z.faithful) (j := 2*count G)
    N.even N.digits N.room (Nat.le_refl _) (fun i => N.ranked_at (live i)) pos
    (fun i => by rw [← pos]; exact (edges i).enabled) ?_
    (fun i => track.routed spec.1 (Nat.zero_le i)) (spec.2 track) preserves ?_ ?_ ?_ ?_ safe
  · change Round.Routes K _ d 0 (N.cfg (π 0).1 (μ 0)).raw.val
    rw [first,initial]
    exact (N.start p bad).2.2.1
  · intro i quiet exactStep
    have eq := N.faithful (p := (π (i+1)).1) (H i).input ((faith i).mp exactStep).1
    have dest : c (i+1) = (N.send (π (i+1)).1 (y i)).cfg := congrArg Occ.cfg (H i).dest
    exact dest.trans (eq.trans ((H i).blank (fun ht => quiet ((hit i).mpr ht))).2.1)
  · change N.mem (π 0).1 (μ 0) = N.lower.initial (N.cfg (π 0).1 (μ 0))
    rw [first,initial]
    exact (N.start p bad).2.2.2
  · intro i quiet
    exact ((H i).blank (fun ht => quiet ((hit i).mpr ht))).2.2
  · intro i
    have same : (¬Block.atHit π i ∧ z.faithful i) ↔
        N.keep (c i) (π i).2.1 (π (i+1)).1 (y i) := by
      rw [hit,faith]
      rfl
    dsimp only
    constructor
    · intro ok
      exact (H i).policy.trans (ite_eq_left (same.mp ok))
    · intro no
      exact (H i).policy.trans (ite_eq_right (fun yes => no (same.mpr yes)))

end
end Index.HitGame.Section.Network

namespace Index.Factor.Optimized
open HitGame.Section

theorem even_assembly : EvenAssembly := by
  intro G K d b h m t even _ base digits budget _ hm room lower
  let N : Network t b h m K d := ⟨lower,by omega,by omega,even,budget,by
    dsimp only [count] at *
    omega,hm⟩
  exact ⟨N.init,N.table,N.legal,N.spoils⟩

theorem section_spoiling : SectionSpoiling := of_even_assembly even_assembly

theorem works (G : Game) : Works G (bound G).memory (bound G).corr :=
  effective section_spoiling G

theorem simultaneous : SimultaneousSpoiling := sufficient section_spoiling

end Index.Factor.Optimized
