import Index.Pair.Finite

namespace Index.Limit
open Round

structure Arena where
  V : Type
  U : Type
  D : Type
  defaultD : D
  vertices : Listing V
  moves : Listing U
  dirs : Listing D
  eq : DecidableEq V
  eqU : DecidableEq U
  eqD : DecidableEq D
  legal : V → U → Bool
  next : V → U → D → V
  acc : (V × U × D → Bool) → Bool

namespace Arena
variable (F : Arena)
abbrev Sym := F.V × F.U × F.D

def Accept (v : Nat → F.V) (u : Nat → F.U) (d : Nat → F.D) : Prop :=
  ∃ mask : F.Sym → Bool, (∀ e, mask e = true ↔ Often (fun i => (v i,u i,d i) = e)) ∧ F.acc mask

structure Eve (x : F.V) where
  S : Type
  states : Listing S
  start : S
  pos : S → F.V
  play : S → F.U
  update : S → F.D → S
  init : pos start = x
  legal : ∀ s, F.legal (pos s) (play s)
  step : ∀ s d, pos (update s d) = F.next (pos s) (play s) d
  fair : ∀ (s : Nat → S) (d : Nat → F.D), s 0 = start →
    (∀ i, s (i+1) = update (s i) (d i)) →
    F.Accept (fun i => pos (s i)) (fun i => play (s i)) d

structure Adam (x : F.V) where
  S : Type
  states : Listing S
  start : S
  reply : S → F.V → F.U → F.D
  update : S → F.V → F.U → S
  unfair : ∀ (s : Nat → S) (v : Nat → F.V) (u : Nat → F.U), s 0 = start → v 0 = x →
    (∀ i, F.legal (v i) (u i) = true) →
    (∀ i, s (i+1) = update (s i) (v i) (u i)) →
    (∀ i, v (i+1) = F.next (v i) (u i) (reply (s i) (v i) (u i))) →
    ¬ F.Accept v u (fun i => reply (s i) (v i) (u i))
end Arena

structure Solver where
  test : (F : Arena) → F.V → Bool
  yes : ∀ (F : Arena) (x : F.V), test F x = true → Nonempty (F.Eve x)
  no : ∀ (F : Arena) (x : F.V), test F x = false → Nonempty (F.Adam x)

end Index.Limit
