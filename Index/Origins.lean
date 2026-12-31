import Index.HitGame
import Index.Reset
import Index.Path

/-! At a greatest even target, concatenate Eve's successful blocks outside
the fixed point of the losing operator. This gives ranks for all required
origins without appealing to game determinacy. -/
namespace Index.HitGame
open Factor Ranks

variable {G : Game} {K d b : Nat} {t : Tree G} {A : Family G K d}

namespace Concat

/-- At each completed hit we change the root of the active block and
discard its local history. The pending maximum is for the current step. -/
private structure Frame (G : Game) (K d : Nat) where
  root : Config G K d
  localHist : History G
  pending : Option (Fin G.colors)

private def step (t : Tree G) (f : Frame G K d) (z : Step G) : Frame G K d :=
  if Block.topHit z then
    let y := charge t (K := K) (d := d) f.root.raw f.pending z.1 z.2.1
    -- Off the strategy the update may overflow. No such case is reachable.
    let raw := if h : y < K^d then ⟨y,h⟩ else f.root.raw
    ⟨⟨nextPos t z.1 z.2.1 z.2.2,none,raw⟩,[],none⟩
  else
    ⟨f.root,f.localHist ++ [z],some (pendingMax f.pending (src t z.1 z.2.1))⟩

private def frame (t : Tree G) (c : Config G K d) (w : History G) :=
  w.foldl (step t) ⟨c,[],c.pending⟩

private theorem snoc (c : Config G K d) (w : History G) (z : Step G) :
    frame t c (w ++ [z]) = step t (frame t c w) z := by
  simp [frame,List.foldl_append]

private theorem hit_iff (z : Step G) : Block.topHit z = true ↔ top z.2.1 := by
  simp [Block.topHit,target,top]

/-- Every hit-free extension stays in the same block with the exact
completed steps (including their original replies). -/
private theorem free_append (c : Config G K d) (l m : History G)
    (free : ∀ z ∈ m, Block.topHit z ≠ true) :
    (frame t c (l ++ m)).root = (frame t c l).root ∧
    (frame t c (l ++ m)).localHist = (frame t c l).localHist ++ m := by
  induction m generalizing l with
  | nil => simp
  | cons z m ih =>
    have hz := free z (by simp)
    rw [show l ++ z :: m = l ++ [z] ++ m by simp]
    obtain ⟨eq,hist⟩ := ih (l ++ [z]) (fun a ha => free a (by simp [ha]))
    rw [eq,hist,snoc]
    simp [step,hz]

private def value (u : Option (Fin G.colors)) := (u.map Fin.val).getD 0

private theorem value_max (u : Option (Fin G.colors)) (p : Fin G.colors) :
    (pendingMax u p).val = max (value u) p.val := by
  cases u with
  | none => simp [pendingMax,value]
  | some q =>
    simp [pendingMax,value]
    split <;> omega

private def strategy (t : Tree G) (c : Config G K d)
    (σ : Config G K d → Eve G) : Eve G :=
  fun w => σ (frame t c w).root (frame t c w).localHist

private abbrev plays (t : Tree G) (c : Config G K d)
    (σ : Config G K d → Eve G) :=
  Reach t (fun w x a => strategy t c σ w x = some a)
    (fun _ _ _ _ _ => True) c.pos ()

private def winWith (t : Tree G) (b : Nat) (A : Family G K d)
    (c : Config G K d) (s : Eve G) :=
    (∀ w x u, lower t c s w x u →
      Safe t b w ∧ ∃ a, enabled t x a ∧ s w x = some a ∧
        (top a → ∀ r, listed t x a r →
          ∃ lt : charge t (K := K) (d := d) c.raw u x a < K^d,
            ¬A ⟨nextPos t x a r,none,⟨_,lt⟩⟩)) ∧
    ∀ π, Infinite (lower t c s) π → Parity π

/-- One choice of successful strategies for all roots outside A. -/
private def Successful (t : Tree G) (b : Nat) (A : Family G K d)
    (σ : Config G K d → Eve G) :=
  ∀ c, ¬ A c → winWith t b A c (σ c)

private theorem choose (h : ∀ c, ¬ A c → wins t b A c) :
    ∃ σ, Successful t b A σ := by
  apply (Classical.skolem (p := fun c s => ¬ A c → winWith t b A c s)).mp
  intro c
  by_cases outside : ¬ A c
  · obtain ⟨s,hs⟩ := h c outside
    exact ⟨s,fun _ => hs⟩
  · exact ⟨fun _ _ => none,fun no => False.elim (outside no)⟩

variable {c : Config G K d} {σ : Config G K d → Eve G}
  {w : History G} {x : Pos G} {i : Unit}

/-- The current block is legal, and both numerical components agree with
the actual history read from scratch (we allow an arbitrary initial raw
value). -/
private structure Tracked (t : Tree G) (A : Family G K d) (c : Config G K d)
    (σ : Config G K d → Eve G) (w : History G) (x : Pos G) : Prop where
  outside : ¬ A (frame t c w).root
  segment : lower t (frame t c w).root (σ (frame t c w).root)
    (frame t c w).localHist x (frame t c w).pending
  raw : Round.run K c.raw.val (Block.actions t w) = (frame t c w).root.raw.val
  pending : Block.carry (source t) Block.topHit 0 w = value (frame t c w).pending

private theorem new_raw (h : Tracked t A c σ w x) (z : Step G) :
    Round.run K c.raw.val (Block.actions t (w ++ [z])) =
      if Block.topHit z then
        charge t (K := K) (d := d) (frame t c w).root.raw
          (frame t c w).pending z.1 z.2.1
      else (frame t c w).root.raw.val := by
  have raw := h.raw
  unfold Block.actions at raw ⊢
  rw [Block.emit_append,List.map_append,Round.run_append,raw,h.pending]
  simp only [Block.emit, List.map_cons,List.map_nil]
  split <;> simp [Round.run,Block.action,Round.update,charge,value_max,src,source]

private theorem new_pending (h : Tracked t A c σ w x) (z : Step G) :
    Block.carry (source t) Block.topHit 0 (w ++ [z]) =
      value (frame t c (w ++ [z])).pending := by
  rw [snoc,Block.carry,List.foldl_append]
  change Block.next (source t) Block.topHit (Block.carry (source t) Block.topHit 0 w) z = _
  rw [h.pending]
  unfold step Block.next
  split <;> simp [value,value_max,source,src]

private theorem track (success : Successful t b A σ) (outside : ¬ A c)
    (empty : c.pending = none) (p : plays t c σ w x i) :
    Tracked t A c σ w x := by
  induction p with
  | start =>
    refine ⟨outside,.start,rfl,?_⟩
    change 0 = value c.pending
    rw [empty]
    rfl
  | @extend w x i a r j _ en offer listed _ ih =>
    have raw := new_raw ih (x,a,r)
    by_cases hit : Block.topHit (x,a,r) = true
    · obtain ⟨_,u,_,eq,hit_ok⟩ := (success _ ih.outside).1 _ _ _ ih.segment
      have ea : u = a := Option.some.inj (eq.symm.trans offer)
      subst u
      obtain ⟨lt,out⟩ := hit_ok ((hit_iff _).mp hit) r listed
      refine ⟨?_,?_,?_,new_pending ih _⟩
      · simpa [snoc,step,hit,lt] using out
      · simp only [snoc,step,hit,ite_true]
        exact .start
      · simpa [snoc,step,hit,lt] using raw
    · refine ⟨?_,?_,?_,new_pending ih _⟩
      · simpa [snoc,step,hit] using ih.outside
      · simp only [snoc,step,ite_eq_right hit]
        exact .extend ih.segment en ⟨offer,fun ht => hit ((hit_iff _).mpr ht)⟩ listed rfl
      · simpa [snoc,step,hit] using raw

private theorem prefix_play (p : plays t c σ w x i) {v r : History G}
    (eq : w = v ++ r) : ∃ y j, plays t c σ v y j := by
  induction p generalizing r with
  | start =>
    have hv : v = [] := (List.append_eq_nil_iff.mp eq.symm).1
    rw [hv]
    exact ⟨_,_,.start⟩
  | extend prev en offer listed ans ih =>
    rcases List.eq_nil_or_concat r with rfl | ⟨s,z,rfl⟩
    · rw [List.append_nil] at eq
      rw [← eq]
      exact ⟨_,(),.extend prev en offer listed ans⟩
    · rw [List.concat_eq_append,← List.append_assoc] at eq
      exact ih (List.append_inj_left' eq rfl)

private theorem below (success : Successful t b A σ) (outside : ¬ A c)
    (empty : c.pending = none) (p : plays t c σ w x i) : Block.BelowTop t b w := by
  apply Block.belowTop_iff.mpr
  intro l m r eq free
  obtain ⟨_,_,pp⟩ := prefix_play p eq
  have h := track success outside empty pp
  have safe := ((success _ h.outside).1 _ _ _ h.segment).1
  rw [(free_append c l m free).2] at safe
  exact safe.tail

/-- Reachability only extends on actual replies. Thus the current word
includes the last unfinished block and omits any terminal offer. -/
private theorem finite (success : Successful t b A σ) (outside : ¬ A c)
    (empty : c.pending = none) (base : 0 < K) (digits : G.colors / 2 ≤ d)
    (budget : 2 * (K^d - 1) + 2 ≤ b) (p : plays t c σ w x i) :
    Safe t b w ∧ ∃ a, enabled t x a ∧ strategy t c σ w x = some a := by
  have h := track success outside empty p
  obtain ⟨_,a,en,eq,_⟩ := (success _ h.outside).1 _ _ _ h.segment
  refine ⟨?_,a,en,eq⟩
  have avoid : ∀ l r, w = l ++ r → Round.run K c.raw.val (Block.actions t l) < K^d := by
    intro l r e
    obtain ⟨_,_,pp⟩ := prefix_play p e
    rw [(track success outside empty pp).raw]
    exact (frame t c l).root.raw.isLt
  have safe := Block.factor_safe_of_no_overflow digits (below success outside empty p) base avoid
  rwa [Nat.max_eq_left budget] at safe

open Block in
/-- The first cut after which no hits occur is a genuine block start,
including when there were no hits at all. -/
private theorem last_start (t : Tree G) (c : Config G K d) (π : Nat → Step G)
    (few : ¬ Round.Often (atHit π)) :
    ∃ n, (frame t c (past π n)).localHist = [] ∧ ∀ i ≥ n, ¬ atHit π i := by
  obtain ⟨n,silent,least⟩ := Round.least_nat (Round.not_often few)
  refine ⟨n,?_,silent⟩
  cases n with
  | zero => rfl
  | succ n =>
    have hit : topHit (π n) = true := by
      apply Classical.byContradiction
      intro no
      have := least n (by
        intro j hj
        by_cases eq : j = n
        · exact eq.symm ▸ no
        exact silent j (by omega))
      omega
    rw [show past π (n+1) = past π n ++ [π n] by simp [past,List.range_succ],snoc]
    simp [step,hit]

open Block in
private theorem final_block (success : Successful t b A σ) (outside : ¬ A c)
    (empty : c.pending = none) (π : Nat → Step G) (inf : Infinite (plays t c σ) π)
    (n : Nat) (restart : (frame t c (past π n)).localHist = [])
    (silent : ∀ i ≥ n, ¬ atHit π i) : Parity (fun j => π (n+j)) := by
  obtain ⟨_,_,p⟩ := inf n
  apply (success _ (track success outside empty p).outside).2
  intro k
  obtain ⟨x,_,q⟩ := inf (n+k)
  have path := (track success outside empty q).segment
  let m := past (fun j => π (n+j)) k
  have split : (List.range (n+k)).map π = past π n ++ m := by
    simp [past,m,List.range_add,Function.comp_def]
  have free : ∀ z ∈ m, topHit z ≠ true := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact silent _ (by omega)
  obtain ⟨root,hist⟩ := free_append (t := t) c (past π n) m free
  rw [split,root,hist,restart,List.nil_append] at path
  exact ⟨x,_,path⟩

private theorem infinite (success : Successful t b A σ) (outside : ¬ A c)
    (empty : c.pending = none) (even : (G.lo + G.width) % 2 = 0)
    (π : Nat → Step G) (inf : Infinite (plays t c σ) π) : Parity π := by
  by_cases often : Round.Often (Block.atHit π)
  · refine ⟨G.lo + G.width,even,?_,0,fun j _ => ?_⟩
    · intro n
      obtain ⟨j,ge,hit⟩ := often n
      exact ⟨j,ge,of_decide_eq_true hit⟩
    · exact Nat.add_le_add_left (Nat.le_of_lt_succ (π j).2.1.2.isLt) _
  obtain ⟨n,restart,silent⟩ := last_start t c π often
  obtain ⟨e,he,recurs,k,bound⟩ := final_block success outside empty π inf n restart silent
  refine ⟨e,he,?_,n+k,?_⟩
  · intro l
    obtain ⟨j,hj,h⟩ := recurs l
    exact ⟨n+j,by omega,h⟩
  · intro i hi
    have := bound (i-n) (by omega)
    simpa [show n+(i-n) = i by omega] using this

end Concat

/-- Eve can concatenate winning blocks outside any region A for which
every outside configuration wins against A. The fresh origin must have
an empty accumulator. The starting raw value can be any finite code. -/
theorem concat_wins (blocks : ∀ c, ¬ A c → wins t b A c)
    {c : Config G K d} (outside : ¬ A c) (empty : c.pending = none)
    (base : 0 < K) (digits : G.colors / 2 ≤ d) (even : (G.lo + G.width) % 2 = 0)
    (budget : 2 * (K^d - 1) + 2 ≤ b) : EveWins t c.pos b := by
  obtain ⟨σ,success⟩ := Concat.choose blocks
  exact ⟨Concat.strategy t c σ,
    fun _ _ _ p => Concat.finite success outside empty base digits budget p,
    Concat.infinite success outside empty even⟩

/-- All required origins enter the iteration at empty pending maximum
and raw zero. No assumptions on an Adam strategy are needed. -/
theorem ranked_origin {x : Pos G} (base : 0 < K) (digits : G.colors / 2 ≤ d)
    (even : (G.lo + G.width) % 2 = 0) (budget : 2 * K^d + 2 ≤ b)
    (required : ¬ EveWins t x b) :
    ranked (losing (K := K) (d := d) t b) ⟨x,none,⟨0,Nat.pow_pos base⟩⟩ := by
  apply Classical.byContradiction
  intro outside
  apply required
  refine concat_wins ?_ outside rfl base digits even (by omega)
  intro c out
  apply Classical.byContradiction
  intro failure
  apply out
  rw [fixed (monotone t b)]
  exact failure

end Index.HitGame
