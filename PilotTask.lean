import PilotTypes
import Index.Limit.Decide

namespace Pilot.Tree
open Index Index.Limit Pilot.Games
variable {X : Type 1} {e : X → Store} {n : Nat}
    {F : X → Task} {a : ∀ x, (F x).V → Nat} {b : ∀ x, (F x).U → Nat}

def sName : SOp → Nat
 | .clear => 0
 | .hold => 1
 | .increment => 2
 | .checkReset => 3

def bName : BOp → Nat
 | .clear => 0
 | .hold => 1
 | .incrementCheck => 2

structure Input (e : X → Store) (n : Nat) (F : X → Task)
    (a : ∀ x, (F x).V → Nat) (b : ∀ x, (F x).U → Nat) : Prop where
  vs : Presents e n (fun x => (F x).vertices) a
  us : Presents e n (fun x => (F x).moves) b
  ns : Builds e n (fun x => (F x).ns)
  nb : Builds e n (fun x => (F x).nb)
  initial : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (v : ∀ y : Y, (F (p y)).V),
    Builds d m (fun y => a (p y) (v y)) →
    Tests d m (fun y => (F (p y)).initial (v y))
  legal : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (v : ∀ y : Y, (F (p y)).V) (u : ∀ y : Y, (F (p y)).U),
    Builds d m (fun y => a (p y) (v y)) →
    Builds d m (fun y => b (p y) (u y)) →
    Tests d m (fun y => (F (p y)).legal (v y) (u y))
  next : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (v : ∀ y : Y, (F (p y)).V) (u : ∀ y : Y, (F (p y)).U) (r : Y → Bool),
    Builds d m (fun y => a (p y) (v y)) →
    Builds d m (fun y => b (p y) (u y)) →
    Builds d m (fun y => Bool.toNat (r y)) →
    Builds d m (fun y => a (p y) ((F (p y)).next (v y) (u y) (r y)))
  sp : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (v : ∀ y : Y, (F (p y)).V) (u : ∀ y : Y, (F (p y)).U) (r : Y → Bool),
    Builds d m (fun y => a (p y) (v y)) →
    Builds d m (fun y => b (p y) (u y)) →
    Builds d m (fun y => Bool.toNat (r y)) →
    Builds d m (fun y => (F (p y)).sp (v y) (u y) (r y))
  bp : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (v : ∀ y : Y, (F (p y)).V) (u : ∀ y : Y, (F (p y)).U) (r : Y → Bool),
    Builds d m (fun y => a (p y) (v y)) →
    Builds d m (fun y => b (p y) (u y)) →
    Builds d m (fun y => Bool.toNat (r y)) →
    Builds d m (fun y => (F (p y)).bp (v y) (u y) (r y))
  sop : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (v : ∀ y : Y, (F (p y)).V) (u : ∀ y : Y, (F (p y)).U) (r : Y → Bool) (c : ∀ y : Y, Fin (F (p y)).ns),
    Builds d m (fun y => a (p y) (v y)) →
    Builds d m (fun y => b (p y) (u y)) →
    Builds d m (fun y => Bool.toNat (r y)) →
    Builds d m (fun y => Fin.val (c y)) →
    Builds d m (fun y => sName ((F (p y)).sop (v y) (u y) (r y) (c y)))
  bop : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ (v : ∀ y : Y, (F (p y)).V) (u : ∀ y : Y, (F (p y)).U) (r : Y → Bool) (c : ∀ y : Y, Fin (F (p y)).nb),
    Builds d m (fun y => a (p y) (v y)) →
    Builds d m (fun y => b (p y) (u y)) →
    Builds d m (fun y => Bool.toNat (r y)) →
    Builds d m (fun y => Fin.val (c y)) →
    Builds d m (fun y => bName ((F (p y)).bop (v y) (u y) (r y) (c y)))
end Pilot.Tree
