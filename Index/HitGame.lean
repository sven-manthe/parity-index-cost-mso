import Index.Block
import Index.Stages

/-! Block operator at a greatest even target. A legal offer without a
response succeeds and charges nothing, even when labelled by the top. -/
namespace Index.HitGame
open Factor Ranks

structure Config (G : Game) (K d : Nat) where
  pos : Pos G
  pending : Option (Fin G.colors)
  raw : Fin (K^d)

variable {G : Game} {K d : Nat}

def top (a : Offer G) := a.2.val = G.width

def promote (a : Offer G) : Offer G := (a.1,⟨G.width,by omega⟩)

def pendingMax (u : Option (Fin G.colors)) (p : Fin G.colors) :=
  match u with
  | none => p
  | some q => if q.val ≤ p.val then p else q

variable (t : Tree G)
def src (x : Pos G) (a : Offer G) := G.source (t x.1) x.2 a.1

def charge (z : Fin (K^d)) (u : Option (Fin G.colors)) (x : Pos G) (a : Offer G) :=
  let p := (pendingMax u (src t x a)).val
  Round.update K (p/2) (p%2) z.val

abbrev Family (G : Game) (K d : Nat) := Region (Config G K d)

/-- Segments carry the pending maximum, which is determined by the
history and the start. Only completed lower rounds are extended. -/
abbrev lower (c : Config G K d) (σ : Eve G) :=
  Reach t (fun w x a => σ w x = some a ∧ ¬top a)
    (fun x u a _ u' => u' = some (pendingMax u (src t x a))) c.pos c.pending

def wins (b : Nat) (A : Family G K d) (c : Config G K d) :=
  ∃ σ : Eve G,
    (∀ w x u, lower t c σ w x u →
      Safe t b w ∧ ∃ a, enabled t x a ∧ σ w x = some a ∧
        (top a → ∀ r, listed t x a r →
          ∃ lt : charge t (K := K) (d := d) c.raw u x a < K^d,
            ¬A ⟨nextPos t x a r,none,⟨_,lt⟩⟩)) ∧
    ∀ π, Infinite (lower t c σ) π → Parity π

def losing (b : Nat) : Operator (Config G K d) :=
  fun A c => ¬wins t b A c

theorem monotone (b : Nat) : Mono (losing (K := K) (d := d) t b) := by
  intro A B sub c fail win
  obtain ⟨σ,good,par⟩ := win
  apply fail
  refine ⟨σ,fun w x u hist => ?_,par⟩
  obtain ⟨safe,a,hen,eq,hit⟩ := good w x u hist
  refine ⟨safe,a,hen,eq,fun ha r hr => ?_⟩
  obtain ⟨lt,out⟩ := hit ha r hr
  exact ⟨lt,fun inside => out (sub _ inside)⟩

theorem empty_safe (b : Nat) : Safe t b [] := by
  intro p e l r blocks _ _ eq good
  cases blocks with
  | nil => simp
  | cons a rest =>
    obtain ⟨⟨⟨z,hz,_⟩,_⟩,_⟩ := good a (by simp)
    have mem : z ∈ ([] : History G) := by rw [eq]; simp [hz]
    simp at mem

variable {t} {b : Nat} {c : Config G K d} {A : Family G K d}

theorem first_hit (a : Offer G) (en : enabled t c.pos a) (ha : top a)
    (succ : ∀ r, listed t c.pos a r →
      ∃ lt : charge t (K := K) (d := d) c.raw c.pending c.pos a < K^d,
        ¬A ⟨nextPos t c.pos a r,none,⟨_,lt⟩⟩) :
    wins t b A c := by
  let σ : Eve G := fun _ _ => some a
  have stop {w x u} (p : lower t c σ w x u) : w = [] ∧ x = c.pos ∧ u = c.pending := by
    cases p with
    | start => exact ⟨rfl,rfl,rfl⟩
    | extend _ _ offer _ _ => exact False.elim (offer.2 (Option.some.inj offer.1 ▸ ha))
  refine ⟨σ,?_,?_⟩
  · intro w x u p
    obtain ⟨rfl,rfl,rfl⟩ := stop p
    exact ⟨empty_safe t b,a,en,rfl,fun _ => succ⟩
  · intro π inf
    obtain ⟨_,_,p⟩ := inf 1
    have := (stop p).1
    simp at this

/-- At every first entry one can choose an actual hit reply. It either
overflows or produces a ranked configuration of strictly smaller rank. -/
theorem hit_reply (rnk : ranked (losing t b) c) (a : Offer G)
    (en : enabled t c.pos a) (ha : top a) :
    ∃ r, listed t c.pos a r ∧
      ∀ lt : charge t (K := K) (d := d) c.raw c.pending c.pos a < K^d,
        let y : Config G K d := ⟨nextPos t c.pos a r,none,⟨_,lt⟩⟩
        ranked (losing t b) y ∧
          Earlier (losing t b) (rank (losing t b) y) (rank (losing t b) c) := by
  have bad := enters (monotone t b) rnk
  apply Classical.byContradiction
  intro no
  apply bad
  apply first_hit a en ha
  intro r hr
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨r,hr,fun lt => ?_⟩
  apply before_section (monotone t b) rank_stage
  exact Classical.byContradiction (fun out => fail ⟨lt,out⟩)

theorem no_terminal (rnk : ranked (losing t b) c) (a : Offer G)
    (en : enabled t c.pos a) : ∃ r, listed t c.pos a r := by
  obtain ⟨r,hr,_⟩ := hit_reply rnk (promote a) en rfl
  exact ⟨r,hr⟩
end Index.HitGame
