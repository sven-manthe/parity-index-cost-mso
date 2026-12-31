import Cost.Convert

/-! Guess one label with the whole transition. The two constructions
have opposite variance because one counts low runs and the other high
runs. Neither construction projects directions separately. -/
namespace Cost
open Index Index.Factor
variable {l m : Nat} {A : Type}

def join (f : Fin l → A → Fin m) (t : InputTree l) (x : Addr → A) : InputTree m :=
  fun u => f (t u) (x u)

namespace BTree
variable (B : BTree m) (s : Listing A) (f : Fin l → A → Fin m)

def choices := s.prod (Listing.fin B.actions)

def infimum : BTree l where
  states := B.states
  actions := (B.choices s).elems.length
  digits := B.digits
  pairs := B.pairs
  initial := B.initial
  enabled x q a := let p := (B.choices s).read a; B.enabled (f x p.1) q p.2
  target x q a := let p := (B.choices s).read a; B.target (f x p.1) q p.2
  color x q a := let p := (B.choices s).read a; B.color (f x p.1) q p.2
  ops x q a := let p := (B.choices s).read a; B.ops (f x p.1) q p.2

theorem infimum_iff (t : InputTree l) (b : Nat) :
    (B.infimum s f).low t b ↔ ∃ x, B.low (join f t x) b := by
  constructor
  · rintro ⟨R⟩
    exact ⟨fun u => ((B.choices s).read (R.a u)).1,
      ⟨⟨R.q,fun u => ((B.choices s).read (R.a u)).2,R.count,R.init,R.zero,
        R.legal,R.step,R.update,R.cap,R.parity⟩⟩⟩
  · rintro ⟨x,⟨R⟩⟩
    obtain ⟨a,eq⟩ := Classical.axiomOfChoice (fun u => (B.choices s).onto (x u,R.a u))
    refine ⟨⟨R.q,a,R.count,R.init,R.zero,?_,?_,?_,R.cap,?_⟩⟩
    · intro u; simp only [infimum,eq]; exact R.legal u
    · intro u d; simp only [infimum,eq]; exact R.step u d
    · intro u d; simp only [infimum,eq]; exact R.update u d
    · intro δ; simp only [infimum,eq]; exact R.parity δ

end BTree

variable (S : STree m) (s : Listing A) (f : Fin l → A → Fin m)

def supremum : STree l where
  Q := S.Q
  M := A × S.M
  C := S.C
  states := S.states
  moves := s.prod S.moves
  counters := S.counters
  stateEq := S.stateEq
  start := S.start
  legal q x a := S.legal q (f x a.1) a.2
  next q x a := S.next q (f x a.1) a.2
  priority q x a := S.priority q (f x a.1) a.2
  action q x a := S.action q (f x a.1) a.2

theorem guessed_ray (t : InputTree l) (ρ : Addr → A × S.M) (δ : Word.Ray) (k : Nat) :
    (supremum S s f).rayHigh t ρ δ k ↔
      S.rayHigh (join f t (fun u => (ρ u).1)) (fun u => (ρ u).2) δ k := by
  have eq (i) : (supremum S s f).rayState t ρ δ i =
      S.rayState (join f t (fun u => (ρ u).1)) (fun u => (ρ u).2) δ i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact congrArg (fun q => S.next q (f (t (Odd.pref δ i)) (ρ (Odd.pref δ i)).1)
        (ρ (Odd.pref δ i)).2 (δ i)) ih
  unfold STree.rayHigh
  rw [funext eq]
  rfl

theorem supremum_iff (t : InputTree l) (k : Nat) :
    (supremum S s f).high t k ↔ ∃ x, S.high (join f t x) k := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨fun u => (ρ u).1,fun u => (ρ u).2,fun δ => (guessed_ray S s f t ρ δ k).mp (h δ)⟩
  · rintro ⟨x,ρ,h⟩
    exact ⟨fun u => (x u,ρ u),fun δ => (guessed_ray S s f t (fun u => (x u,ρ u)) δ k).mpr (h δ)⟩

end Cost
