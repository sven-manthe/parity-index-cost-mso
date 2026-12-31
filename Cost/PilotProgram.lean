import Cost.PilotStack

namespace Cost.Computation
open Pilot Index
open Cost.Projection.DomainCode (compose)

variable {X : Type 1} {e : X → Store} {n : Nat}
    {k b : X → Nat} {xs : X → List Nat} {P : ∀ x, Pred (k x)}

def empty : Spec := fun z => z = 0

def Trace {k : Nat} (b : Nat) (xs : List Nat) (P : Pred k) :=
  Run b xs empty (push P empty)

def remaining {k : Nat} (b : Nat) (xs : List Nat) (P : Pred k) (i : Nat) : Spec :=
  fun z => ∃ S, Run b (xs.take (xs.length-i)) S (push P empty) ∧ S z

theorem next {k b i z : Nat} {xs : List Nat} {P : Pred k} (small : i < xs.length)
    (ok : remaining b xs P i z) :
    ∃ S T, Step b (Pilot.priority (pack xs) (xs.length-(i+1))) S T ∧ S z ∧
      ∀ a, T a → remaining b xs P (i+1) a := by
  obtain ⟨S,run,v⟩ := ok
  let j := xs.length-(i+1)
  have lt : j < xs.length := by unfold j; omega
  rw [show xs.length-i = j+1 by unfold j; omega,List.take_succ_eq_append_getElem lt,run_append] at run
  obtain ⟨T,⟨U,eq,step⟩,rest⟩ := run
  change S = U at eq
  subst U
  rw [priority_eq _ _ lt]
  exact ⟨S,T,step,v,fun a g => ⟨T,rest,g⟩⟩

theorem evaluate (ok : ∀ x, Trace (b x) (xs x) (P x)) :
    Lang (fun x _ => pair (pack (xs x)) (b x)) 1 P := by
  let w x := pair (pack (xs x)) (b x)
  let d (x : X) (_ : Nat) := w x
  have raw : Builds d 1 w := proj (i := 0) (by decide)
  have data := raw.head
  simp only [w,head,select_pair] at data
  have size := data.len.congr (g := fun x => (xs x).length) (by intro; rw [len_ok])
  have result : Makes d 1 (fun x => remaining (b x) (xs x) (P x) (xs x).length) := by
    refine loop (w := w) size (fun x => remaining (b x) (xs x) (P x)) ⟨_,constant 0,?_⟩ ?_
    · intro x
      exact ⟨empty,by simpa using (show Run (b x) (xs x) empty _ from ok x),rfl⟩
    · intro Y D m p enc i z bi bz lt prev
      have args := enc.head
      have cap := enc.tail
      simp only [w,head,tail,select_pair] at args cap
      have sz := args.len.congr (g := fun y => (xs (p y)).length) (by intro; rw [len_ok])
      obtain ⟨S,h⟩ := Classical.axiomOfChoice (fun y => next (lt y) (prev y))
      obtain ⟨T,st⟩ := Classical.axiomOfChoice h
      obtain ⟨out,run,g⟩ := doStep cap (args.atIndex (sz.sub bi.succ)) bz
        (fun y => (st y).1) (fun y => (st y).2.1)
      exact ⟨_,run,fun y => (st y).2.2 _ (g y)⟩
  obtain ⟨z,bz,v⟩ := result
  apply getLang (s := fun _ => empty) bz
  intro x
  simpa [remaining,Run] using v x

theorem compile (data : Listed e n xs) (cap : Builds e n b) (ok : ∀ x, Trace (b x) (xs x) (P x)) :
    Lang e n P := by
  obtain ⟨A,h,g⟩ := evaluate ok
  exact ⟨A,compose id (data.pair cap) h,g⟩

end Cost.Computation
