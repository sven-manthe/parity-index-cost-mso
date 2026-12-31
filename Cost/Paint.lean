import Cost.Points
import Cost.PrefixClause
import Cost.PrefixEvents

namespace Cost.Prefix
open Index Index.Factor
variable {l m r : Nat} (A : Aut m) (view : Fin m → Fin l) (lift : Fin l → Fin m)
  (hit : Fin r → Fin m → Prop)

abbrev Paint := MarkLetter l (eventTypes A hit).elems.length × Option (Fin (colors A hit))

def Painted (p : Addr → Paint A hit) :=
  ∀ u, (p u).2 = (profileReturns A view (lift ∘ fun a => (p a).1.1) hit).color u

def Exact (p : Addr → Paint A hit) :=
  eventsFor A view lift hit (fun a => (p a).1.1) (fun u => (p u).1.2.1)

def ValidMarks (p : Addr → Paint A hit) :=
  ∀ i c q u, labelsToMark A hit (fun a => (p a).1.2.2) i c q u →
    (profileReturns A view (lift ∘ fun a => (p a).1.1) hit).event c q (hit i) u

def Wanted (p : Addr → Paint A hit) :=
  HasWitness (profileReturns A view (lift ∘ fun a => (p a).1.1) hit) hit
    (labelsToMark A hit (fun a => (p a).1.2.2))

structure WitnessTest where
  check : (Addr → Paint A hit) → Prop
  test : Reg check
  correct : ∀ p, Painted A view lift hit p → Exact A view lift hit p →
    ValidMarks A view lift hit p → (check p ↔ Wanted A view lift hit p)

end Cost.Prefix
