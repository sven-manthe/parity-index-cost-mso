import Index.Origins
import Index.Run
import Index.Path

/-! Recover the exact hit actions of a routed table on safe plays.
No rule is imposed on the memory returned at overflow. The first-flag
estimate is applied before requiring a live successor. -/
namespace Index.HitGame
open Factor Ranks

variable {G : Game} {M h K d v b : Nat}

instance topDecidable (a : Offer G) : Decidable (top a) := by
  unfold top
  infer_instance

def price (t : Tree G) (c : Config G K d) (a : Offer G) :=
  if top a then charge t (K := K) (d := d) c.raw c.pending c.pos a else c.raw.val

def after (t : Tree G) (c : Config G K d) (a : Offer G) :=
  if top a then (none : Option (Fin G.colors))
  else some (pendingMax c.pending (src t c.pos a))

/-- The receiving record must preserve the pending maximum, but its raw
value only has to satisfy the routing comparison. -/
structure Replay (t : Tree G) (T : Table G M) (x : Pos G) (i : Fin M)
    (h K d v b : Nat) (C : Pos G → Fin M → Config G K d)
    (live : Pos G → Fin M → Prop) : Prop where
  start : live x i
  pending : (C x i).pending = none
  init : Round.Routes K v d 0 (C x i).raw.val
  pos : ∀ y j, live y j → (C y j).pos = y
  rk : ∀ y j, live y j → ranked (losing t b) (C y j)
  step : ∀ z l y j, Run.Edge t T z l y j → live z.1 l →
    price t (C z.1 l) z.2.1 < K^d →
    live y j ∧ (C y j).pending = after t (C z.1 l) z.2.1 ∧
      Round.Routes K v d (price t (C z.1 l) z.2.1) (C y j).raw.val

namespace Replay

variable {t : Tree G} {T : Table G M} {x : Pos G} {i : Fin M}
    {C : Pos G → Fin M → Config G K d} {live : Pos G → Fin M → Prop}

private def val (u : Option (Fin G.colors)) := (u.map Fin.val).getD 0

private theorem next_max (u : Option (Fin G.colors)) (a : Fin G.colors) :
    (pendingMax u a).val = max (val u) a.val := by
  cases u with
  | none => simp [pendingMax,val]
  | some q =>
    simp [pendingMax,val]
    split <;> omega

private theorem update (π : Nat → Step G) (c : Config G K d) (raw : Nat → Nat)
    (n : Nat) (at_pos : c.pos = (π n).1) (at_raw : raw n = c.raw.val)
    (at_pending : val c.pending = Block.pending t π n) :
    price t c (π n).2.1 = Round.candidate K (Block.stream t π) raw n ∧
    val (after t c (π n).2.1) = Block.pending t π (n+1) := by
  have hit : Block.topHit (π n) = true ↔ top (π n).2.1 := by
    simp [Block.topHit,target,top]
  rw [Block.pending_succ]
  unfold val at at_pending
  by_cases high : top (π n).2.1
  · simp [price,after,high,Round.candidate,Block.stream,Block.next,hit,
      Block.action,charge,at_pos,at_raw,next_max,at_pending,src,source,val]
  · simp [price,after,high,Round.candidate,Block.stream,Block.next,hit,
      Block.action,at_pos,at_raw,next_max,at_pending,src,source,val,Round.update]

variable (r : Replay t T x i h K d v b C live)
    (digits : G.colors / 2 ≤ d) (even : (G.lo + G.width) % 2 = 0)
    (room : v+h+v < K)

include r digits even room in
/-- The state sequence is given separately from the step stream so that
the final cut of a finite history does not require an outgoing step. -/
private theorem through (π : Nat → Step G) (p : Nat → Pos G) (μ : Nat → Fin M)
    (hx : p 0 = x) (hi : μ 0 = i) (n : Nat)
    (edges : ∀ j < n, (π j).1 = p j ∧ Run.Edge t T (π j) (μ j) (p (j+1)) (μ (j+1)))
    (safe : ∀ j ≤ n, Safe t h (Block.past π j)) :
    live (p n) (μ n) ∧ val (C (p n) (μ n)).pending = Block.pending t π n ∧
    ∀ j < n, price t (C (p j) (μ j)) (π j).2.1 < K^d ∧
      price t (C (p j) (μ j)) (π j).2.1 =
        Round.candidate K (Block.stream t π) (fun k => (C (p k) (μ k)).raw.val) j ∧
      Round.innerAt K v d (Block.stream t π) (fun k => (C (p k) (μ k)).raw.val) j := by
  induction n with
  | zero =>
    rw [hx,hi,r.pending]
    exact ⟨r.start,rfl,fun _ hn => False.elim (Nat.not_lt_zero _ hn)⟩
  | succ n ih =>
    obtain ⟨here,pend,prev⟩ :=
      ih (fun j lt => edges j (by omega)) (fun j le => safe j (by omega))
    obtain ⟨eq,e⟩ := edges n (Nat.lt_succ_self _)
    let raw := fun k => (C (p k) (μ k)).raw.val
    have start : Round.Routes K v d 0 (raw 0) := by
      simpa only [raw,hx,hi] using r.init
    have bound := Block.first_flag t π digits even (safe (n+1) (Nat.le_refl _))
      room start (fun j lt => (prev j lt).2.2)
    obtain ⟨cost,next⟩ := update π _ raw n ((r.pos _ _ here).trans eq.symm) rfl pend
    have lt := cost.symm ▸ bound
    have result := r.step _ _ _ _ e
    rw [eq] at result
    obtain ⟨there,pending,route⟩ := result here lt
    refine ⟨there,pending ▸ next,fun j hj => ?_⟩
    by_cases at_n : j = n
    · subst j
      rw [cost] at route
      exact ⟨lt,cost,route⟩
    exact prev j (by omega)

private theorem safe_past {π : Nat → Step G} {w : History G}
    (read : ∀ n (hn : n < w.length), π n = w[n])
    (safe : Safe t h w) (j : Nat) (le : j ≤ w.length) :
    Safe t h (Block.past π j) := by
  have eq : Block.past π j = w.take j := by
    apply List.ext_getElem (by simp [Block.past,Nat.min_eq_left le])
    intro k hk hk'
    unfold Block.past at hk ⊢
    rw [List.getElem_map,List.getElem_range,List.getElem_take,read k]
  rw [eq]
  intro p e l s blocks hp he cut good
  apply safe p e l (s ++ w.drop j) blocks hp he _ good
  calc w = w.take j ++ w.drop j := (List.take_append_drop _ _).symm
       _ = _ := by rw [cut,List.append_assoc]

include r digits even room in
/-- This covers successful stops at any offer. A dummy continuation is
used for indexing only when at least one step has been completed. -/
theorem finite {w : History G} {y : Pos G} {j : Fin M}
    (path : follows t T x i w y j) (safe : Safe t h w) : live y j := by
  obtain ⟨p,μ,hx,hi,hy,hj,edges⟩ := Run.finite_iff.mp path
  rw [← hy,← hj]
  by_cases nil : w = []
  · rw [nil,List.length_nil,hx,hi]
    exact r.start
  · obtain ⟨z,_⟩ := List.exists_mem_of_ne_nil w nil
    let π := fun n : Nat => w[n]?.getD z
    have read : ∀ n (hn : n < w.length), π n = w[n] := by
      intro n hn
      simp [π,List.getElem?_eq_getElem hn]
    exact (r.through digits even room π p μ hx hi w.length
      (fun n hn => by rw [read n hn]; exact edges n hn) (safe_past read safe)).1

include r digits even room in
/-- Every safe infinite play is live and every actual candidate is
finite. No premise about behaviour after overflow is used. -/
theorem infinite {π : Nat → Step G} {μ : Nat → Fin M}
    (hx : (π 0).1 = x) (hi : μ 0 = i) (edges : Run.Edges t T π μ)
    (safe : ∀ n, Safe t h ((List.range n).map π)) :
    (∀ n, live (π n).1 (μ n)) ∧
    (∀ n, price t (C (π n).1 (μ n)) (π n).2.1 < K^d) ∧
    (∀ n, price t (C (π n).1 (μ n)) (π n).2.1 =
      Round.candidate K (Block.stream t π) (fun j => (C (π j).1 (μ j)).raw.val) n) := by
  have all := fun n => r.through digits even room π (fun k => (π k).1) μ hx hi n
    (fun j _ => ⟨rfl,edges j⟩) (fun j _ => safe j)
  exact ⟨fun n => (all n).1,
    fun n => ((all (n+1)).2.2 n (by omega)).1,
    fun n => ((all (n+1)).2.2 n (by omega)).2.1⟩

include r digits even room in
/-- To prove spoiling it remains to exclude parity on infinite live
paths with the correct prices and no overflow. -/
theorem spoils (reject : ∀ (π : Nat → Step G) (μ : Nat → Fin M),
    (π 0).1 = x → μ 0 = i → Run.Edges t T π μ →
    (∀ n, live (π n).1 (μ n)) →
    (∀ n, price t (C (π n).1 (μ n)) (π n).2.1 < K^d) →
    (∀ n, price t (C (π n).1 (μ n)) (π n).2.1 =
      Round.candidate K (Block.stream t π) (fun j => (C (π j).1 (μ j)).raw.val) n) →
    (∀ n, Safe t h ((List.range n).map π)) → ¬ Parity π) :
    Spoils t T i x h := by
  constructor
  · intro w y j path safe a en
    have here := r.finite digits even room path safe
    have at_pos := r.pos _ _ here
    simpa only [at_pos] using no_terminal (r.rk _ _ here) a (by rwa [at_pos])
  · intro π inf safe
    obtain ⟨μ,hi,hx,edges⟩ := Run.infinite_iff.mp inf
    obtain ⟨all,lt,eq⟩ := r.infinite digits even room hx hi edges safe
    exact reject π μ hx hi edges all lt eq safe

end Replay
end Index.HitGame
