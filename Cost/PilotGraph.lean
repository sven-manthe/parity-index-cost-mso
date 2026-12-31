import Cost.PilotPair
import Cost.PilotProjection

/-! Regularity of the graph of the one-set decoder. A shift by a
fixed address needs only finitely many intermediate Boolean tracks. -/
namespace Cost.Computation
open Pilot Pilot.Finite Index Index.Factor
open Machine.Shape.Five (Codec)

variable {L : Type}

def shiftedBit (f g : L → Bool) (w : Addr) := fun t : Addr → L =>
  ∀ u, f (t u) = g (t (u ++ w))

def shiftRegular : ∀ {L : Type} (f g : L → Bool) (w : Addr), Reg (shiftedBit f g w)
  | _, f, g, [] => (Reg.all (fun a => f a = g a)).congr (by intro; simp [shiftedBit])
  | L, f, g, d :: w => by
    let step := Reg.edge (fun (a : L × Bool) b c => b = d → f a.1 = c.2)
    apply (Reg.ex .bool (step.and (shiftRegular Prod.snd (fun a => g a.1) w))).congr
    intro t
    constructor
    · rintro ⟨s,h,q⟩ u
      exact (h u d rfl).trans (by simpa using q (u ++ [d]))
    · intro h
      refine ⟨fun u => g (t (u ++ w)),?_,fun _ => rfl⟩
      intro u b e
      subst b
      simpa using h u
termination_by _ _ _ w => w.length

open scoped Classical in
noncomputable def decoder {α : Type} (a : L → α) (b : L → Bool) (c : Codec α) :
    Reg (fun t : Addr → L => c.decode (fun u => b (t u)) = fun u => a (t u)) := by
  let tests := Reg.every (Listing.fin c.Width)
    (fun i => shiftRegular (fun x : L × Projection.Code.Decoration c.Width => x.2 i)
      (fun x => b x.1) (Projection.Code.suffix i))
  let same := Reg.all (fun x : L × Projection.Code.Decoration c.Width => c.unpack x.2 = a x.1)
  apply (Reg.ex (Listing.arr c.Width .bool) (tests.and same)).congr
  intro t
  constructor
  · rintro ⟨w,h,g⟩
    have eq : w = Projection.Code.decode (fun u => b (t u)) := funext fun u => funext fun i => h i u
    subst w
    exact funext g
  · intro h
    exact ⟨Projection.Code.decode (fun u => b (t u)),fun _ _ => rfl,fun u => congrFun h u⟩

variable {X : Type 1} {e : X → Store} {n k l : Nat}

def inverse (A : Aut l) (f : Fin k → Fin l) : Aut k where
  states := A.states
  initial := A.initial
  priority := A.priority
  delta a := A.delta (f a)

theorem inverse_build {A : X → Index.Table l} (t : Builds e n (fun x => table (A x)))
    (f : Fin k → Fin l) :
    Builds e n (fun x => table (Table.write (inverse (A x).read f))) := by
  apply write _ (Pilot.Finite.countStates t)
  · intro Y d m p h q v
    change ∀ y, Fin (A (p y)).states at q
    apply ((h t).tail.tail.head.lookup v).congr
    intro y
    simp [inverse,table,tail,head,select_pair,lookup_eq,Table.read,List.mem_map,Fin.val_inj]
  · intro Y d m p h q v
    change ∀ y, Fin (A (p y)).states at q
    apply ((h t).tail.tail.tail.head.atIndex v).congr
    intro y
    simp only [table,tail,head,select_pair]
    rw [priority_eq _ _ (by simp),Vector.getElem_toList]
    rfl
  · intro Y d m p h a q i j va vq vi vj
    change ∀ y, Fin (A (p y)).states at q i j
    have v := Projection.Effective.finite_switch a va (fun r _ => (f r).val) (fun _ => constant _)
    apply ((h t).tail.tail.tail.tail.lookup (vq.pair (v.pair (vi.pair vj)))).congr
    intro y
    simp only [table,tail,select_pair,lookup_eq]
    change (decide (tuple (q y,f (a y),i y,j y) ∈ (A (p y)).transitions.map tuple)).toNat = _
    simp [inverse,Table.read,List.mem_map,tuple_eq]

theorem Lang.inverse {A : X → Index.Table l} (t : Builds e n (fun x => table (A x)))
    (f : Bits k → Fin l) :
    Lang e n (fun x s => (A x).accepts (fun u => f (s u))) := by
  refine ⟨_,inverse_build t (fun i => f ((letters k).read i)),?_⟩
  intro x s
  dsimp only
  rw [← Table.accepts_iff,Table.read_write,← Table.accepts_iff (A x)]
  rfl

theorem Lang.fixed {P : Track k → Prop} (r : Reg P) :
    Lang e n (fun _ => P) := by
  refine ⟨fun _ => Table.write (r.code (letters k).read),constant _,?_⟩
  intro x s
  rw [← Table.accepts_iff,Table.read_write]
  exact r.iff _ _

theorem Lang.map {P : X → Track k → Prop} (r : Lang e n P)
    (f : Bits l → Bits k) : Lang e n (fun x t => P x (fun u => f (t u))) := by
  classical
  obtain ⟨A,t,h⟩ := r
  apply (Lang.inverse t (fun a => (letters k).code (f a))).congr
  intro x s
  rw [h]
  have eq : read (k := k) (fun u => (letters k).code (f (s u))) = fun u => f (s u) :=
    funext fun _ => Listing.read_code _ _
  exact iff_of_eq (congrArg (P x) eq)

end Cost.Computation
