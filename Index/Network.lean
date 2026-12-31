import Index.TreePool
import Index.Replay

/-! Interpretation of the finite labels at one even maximum.
The selector may receive extra seeds and extra rank-compatible children.
It need not know which lower private labels are reachable. -/
namespace Index.HitGame.Section
open Factor Factor.Optimized Selection Ranks Classical
noncomputable section

variable {G : Game} {K d h b m : Nat} {t : Tree G}

structure Network (t : Tree G) (b h m K d : Nat) where
  lower : Tables t b h m K d
  base : 0 < K
  digits : G.colors/2 ≤ d
  even : (G.lo+G.width)%2 = 0
  budget : 2*K^d + 2 ≤ b
  room : 2*count G*h + h + 2*count G*h < K
  positive : 0 < m

abbrev Label (G : Game) (m : Nat) := Fin (slots (count G)*m)

namespace Network
variable (N : Network t b h m K d)

-- Use a single choice of pools at all addresses and all entry points.
def layout (_ : Network t b h m K d) : Layout (arena t b K d h) (count G) :=
  ⟨eligible t b h,fun x => (atPos x.cfg).2.isLt,fun a _ hp => eligible_covered t b h a hp⟩

def origin (p : Pos G) : Config G K d := ⟨p,none,⟨0,Nat.pow_pos N.base⟩⟩
def fallback (p : Pos G) : Occ G K d × Fin m := (.seed (N.origin p),⟨0,N.positive⟩)
def read (p : Pos G) (i : Label G m) := N.layout.unpack p.1 i (N.fallback p)
def node (p : Pos G) (i : Label G m) := (N.read p i).1
def mem (p : Pos G) (i : Label G m) := (N.read p i).2
def cfg (p : Pos G) (i : Label G m) := (N.node p i).cfg

def live (p : Pos G) (i : Label G m) :=
  N.layout.pool p.1 (N.node p i) > 0 ∧ (N.cfg p i).pos = p

theorem ranked_at {p : Pos G} {i : Label G m} (l : N.live p i) :
    ranked (losing t b) (N.cfg p i) :=
  (show eligible t b h p.1 (N.node p i) from N.layout.allowed_of l.1).2.1

def send (p : Pos G) (y : Occ G K d) := (N.layout.plan p.1).go y

variable {p : Pos G} {y : Occ G K d}

theorem active (hy : N.layout.inputs p.1 y) : N.layout.pool p.1 (N.send p y) > 0 :=
  (N.layout.good p.1).live _ hy

theorem preserves (hy : N.layout.inputs p.1 y) :
    (N.send p y).cfg.pos = y.cfg.pos ∧ (N.send p y).cfg.pending = y.cfg.pending := by
  apply place_inj.mp
  have act : eligible t b h p.1 (N.send p y) := N.layout.allowed_of (N.active hy)
  have old : eligible t b h p.1 y := hy.1
  exact Prod.ext (act.1.trans old.1.symm) (Fin.ext ((N.layout.good p.1).state y hy))

theorem routes (hy : N.layout.inputs p.1 y) :
    Round.Routes K (2*count G*h) d y.cfg.raw.val (N.send p y).cfg.raw.val :=
  (N.layout.good p.1).compare _ hy

def exactAt (p : Pos G) (y : Occ G K d) :=
  (arena t b K d h).stamp y = (arena t b K d h).stamp (N.send p y)

theorem faithful (hy : N.layout.inputs p.1 y) (ok : N.exactAt p y) :
    (N.send p y).cfg = y.cfg := by
  obtain ⟨a,u⟩ := N.preserves (p := p) hy
  have r : y.cfg.raw.val = (N.send p y).cfg.raw.val := (arena t b K d h).same ok
  have ext {c f : Config G K d} (e : c.pos = f.pos) (l : c.pending = f.pending)
      (z : c.raw.val = f.raw.val) : c = f := by
    cases c; cases f; simp_all only [Config.mk.injEq, Fin.ext_iff, and_self]
  exact ext a u r.symm

def encode (p : Pos G) (y : Occ G K d) (hy : N.layout.inputs p.1 y) (j : Fin m) :=
  N.layout.pack (N.active (p := p) hy) j

theorem receive (hy : N.layout.inputs p.1 y) (pos : y.cfg.pos = p) (j : Fin m) :
    let k := N.encode p y hy j
    N.live p k ∧ N.node p k = N.send p y ∧ N.mem p k = j := by
  have eq : N.read p (N.encode p y hy j) = (N.send p y,j) :=
    N.layout.decode (N.active (p := p) hy) j _
  simp only [live,cfg,node,mem,eq]
  exact ⟨⟨N.active hy,(N.preserves (p := p) hy).1.trans pos⟩,trivial,trivial⟩

theorem seed (p : Pos G) (bad : ¬EveWins t p b) :
    N.layout.inputs p.1 (.seed (N.origin p)) :=
  ⟨eligible_seed h (ranked_origin N.base N.digits N.even N.budget bad),
    fun _ e => by contradiction⟩

-- For a start outside the required set the particular label is irrelevant.
def init (p : Pos G) : Label G m :=
  if bad : ¬EveWins t p b then
    let y := Occ.seed (N.origin p)
    N.encode p y (N.seed p bad) (N.lower.initial (N.send p y).cfg)
  else
    have pos : 0 < count G := Nat.mul_pos (Nat.zero_lt_of_lt p.2.isLt) (by omega)
    have := Nat.one_lt_two_pow (Nat.ne_of_gt pos)
    ⟨0,Nat.mul_pos (Nat.mul_pos pos (by omega)) N.positive⟩

theorem start (p : Pos G) (bad : ¬EveWins t p b) :
    N.live p (N.init p) ∧ (N.cfg p (N.init p)).pending = none ∧
    Round.Routes K (2*count G*h) d 0 (N.cfg p (N.init p)).raw.val ∧
    N.mem p (N.init p) = N.lower.initial (N.cfg p (N.init p)) := by
  rw [init,dite_eq_left bad]
  let y := Occ.seed (N.origin p)
  obtain ⟨l,e,f⟩ := N.receive (p := p) (N.seed p bad) rfl (N.lower.initial (N.send p y).cfg)
  refine ⟨l,?_⟩
  unfold cfg
  rw [e]
  exact ⟨(N.preserves (p := p) (N.seed p bad)).2,N.routes (p := p) (N.seed p bad),f⟩

end Network
end
end Index.HitGame.Section
