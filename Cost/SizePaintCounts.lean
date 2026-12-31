import Cost.Four
import PilotObserverSize

/-! Cardinalities of the actual finite listings in the clause verifier. -/
namespace Cost.Size
open Index Cost.Prefix

theorem option_len {Y : Type} (ls : Listing Y) :
    ls.option.elems.length = ls.elems.length + 1 := by
  simp [Listing.option]

def profiles (q r : Nat) := ((2^q)^(2^r))^q

theorem profiles_len (q r : Nat) :
    (Profile.relations q r).elems.length = profiles q r := by
  simp only [Profile.relations,List.length_map,Listing.arr_len,Listing.func_len,
    Profile.masks,Listing.bool_len,profiles]

variable {m r : Nat} (A : Aut m) (hit : Fin r → Fin m → Prop)

theorem colors_size : colors A hit = profiles A.states r * profiles A.states r := by
  simp only [colors,Cascade.size,Profile.algebra,profiles_len]

def events (q r : Nat) := r * (profiles q r * profiles q r * q)

theorem events_len : (eventTypes A hit).elems.length = events A.states r := by
  simp only [eventTypes,Listing.prod_len,Listing.fin_len,colors_size,events]

def markedLetters (l q r : Nat) := l * (2^(events q r) * 2^(events q r))

theorem markAlphabet_len (l : Nat) :
    (markAlphabet l (eventTypes A hit).elems.length).elems.length = markedLetters l A.states r := by
  simp only [markAlphabet,Listing.prod_len,Listing.fin_len,Listing.arr_len,Listing.bool_len,
    events_len,markedLetters]

def witnessLetters (m q r : Nat) :=
  m * (q * (3 * ((profiles q r * profiles q r * q) * (32 * 32)))^r)

theorem witnesses_len : (Witness.witnesses A hit).elems.length = witnessLetters m A.states r := by
  simp only [Witness.witnesses,Witness.lanes,Listing.prod_len,Listing.fin_len,Listing.arr_len,
    Listing.bool_len,option_len,colors_size,witnessLetters]

def colorStates (q r : Nat) :=
  let p := profiles q r
  (p^p * (p+1)^(p*p)) * ((p*p+1) * (p+1))

theorem coloring_len : (Coloring.listing A hit).elems.length = colorStates A.states r := by
  simp only [Coloring.listing,Listing.prod_len,Cascade.registerListing,Cascade.eventListing,
    Listing.arr_len,option_len,colors_size,Listing.fin_len,Cascade.size,Profile.algebra,
    profiles_len,colorStates]

theorem arrows_len :
    (Listing.bool.func (Profile.relations A.states r)).elems.length = profiles A.states r ^ 2 := by
  simp only [Listing.func_len,Listing.bool_len,profiles_len]

end Cost.Size

namespace Cost.Size
open Pilot
variable {X : Type 1} {e : X → Store} {n : Nat} {l m q r : X → Nat}

theorem profiles_build (hq : Builds e n q) (hr : Builds e n r) :
    Builds e n (fun x => profiles (q x) (r x)) :=
  (((constant 2).pow hq).pow ((constant 2).pow hr)).pow hq

theorem events_build (hq : Builds e n q) (hr : Builds e n r) :
    Builds e n (fun x => events (q x) (r x)) :=
  let p := profiles_build hq hr
  hr.mul ((p.mul p).mul hq)

theorem markedLetters_build (hl : Builds e n l) (hq : Builds e n q) (hr : Builds e n r) :
    Builds e n (fun x => markedLetters (l x) (q x) (r x)) :=
  let bits := (constant 2).pow (events_build hq hr)
  hl.mul (bits.mul bits)

theorem witnessLetters_build (hm : Builds e n m) (hq : Builds e n q) (hr : Builds e n r) :
    Builds e n (fun x => witnessLetters (m x) (q x) (r x)) :=
  let p := profiles_build hq hr
  hm.mul (hq.mul (((constant 3).mul (((p.mul p).mul hq).mul (constant (32*32)))).pow hr))

theorem colorStates_build (hq : Builds e n q) (hr : Builds e n r) :
    Builds e n (fun x => colorStates (q x) (r x)) :=
  let p := profiles_build hq hr
  let c := p.mul p
  ((p.pow p).mul (p.succ.pow c)).mul (c.succ.mul p.succ)

end Cost.Size
