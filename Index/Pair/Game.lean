import Index.Automaton
import Index.Stages
import Index.Recurrent

namespace Index.Pair
open Ranks Round

structure Game where
  V : Type
  U : Type
  D : Type
  defaultD : D
  legal : V → U → Prop
  next : V → U → D → V
  pr : Bool → V → Nat

namespace Game
variable (G : Game)

structure Exit where
  stop : G.V → G.U → G.D → Prop
  ok : G.V → G.U → G.D → Prop

def ongoing : G.Exit := ⟨fun _ _ _ => False, fun _ _ _ => False⟩

def fair (v : Nat → G.V) := ∀ i, MaxEven (fun n => G.pr i (v n))

structure Plan (E : G.Exit) where
  S : Type
  pos : S → G.V
  play : S → G.U
  update : S → G.D → S
  legal : ∀ s, G.legal (pos s) (play s)
  done : ∀ s d, E.stop (pos s) (play s) d → E.ok (pos s) (play s) d
  step : ∀ s d, ¬E.stop (pos s) (play s) d →
    pos (update s d) = G.next (pos s) (play s) d
  inf : ∀ (s : Nat → S) (d : Nat → G.D),
    (∀ n, ¬E.stop (pos (s n)) (play (s n)) (d n)) →
    (∀ n, s (n+1) = update (s n) (d n)) → G.fair (fun n => pos (s n))

def win (E : G.Exit) (v : G.V) := ∃ P : G.Plan E, ∃ s, P.pos s = v

structure Defense (E : G.Exit) (L : Region G.V) where
  reply : G.V → G.U → G.D
  done : ∀ v u, L v → G.legal v u → E.stop v u (reply v u) → ¬ E.ok v u (reply v u)
  step : ∀ v u, L v → G.legal v u → ¬ E.stop v u (reply v u) →
    L (G.next v u (reply v u))
  inf : ∀ (v : Nat → G.V) (u : Nat → G.U), L (v 0) →
    (∀ n, G.legal (v n) (u n)) →
    (∀ n, ¬ E.stop (v n) (u n) (reply (v n) (u n))) →
    (∀ n, v (n+1) = G.next (v n) (u n) (reply (v n) (u n))) → ¬ G.fair v

def Solved (E : G.Exit) := Nonempty (G.Defense E (fun v => ¬G.win E v))

def bounded (E : G.Exit) (m : Bool → Nat) :=
  ∀ v u d, G.legal v u → ¬ E.stop v u d → ∀ i, G.pr i v < m i

def cut (E : G.Exit) (m : Bool → Nat) (i : Bool) (Z : Region G.V) : G.Exit :=
  ⟨fun v u d => E.stop v u d ∨ G.pr i v + 1 = m i,
   fun v u d => (E.stop v u d → E.ok v u d) ∧ (¬ E.stop v u d → Z (G.next v u d))⟩

end Game
end Index.Pair
