import Cost.PilotGraph

/-! Any fixed cost defined by a one-set matrix on the coded input
admits uniform tests on deterministic safety tables over the raw
alphabet. Input letters are numbered with possible redundancies. -/
namespace Cost.Computation.Safety
open Pilot Pilot.Finite Index Index.Factor
open Machine Machine.Shape Machine.Shape.Five
open Projection (rawInput)
open scoped Classical

variable {α : Type} (ls : Listing α)
abbrev width := (alphabet ls).elems.length
abbrev Trees := InputTree (width ls)

theorem nonzero : 0 < width ls :=
  List.length_pos_of_mem ((alphabet ls).covers .start)

noncomputable def letter (a : Computation.Bits (width ls)) : Fin (width ls) :=
  if h : ∃ i, a i = true then h.choose else ⟨0,nonzero ls⟩

noncomputable def inputOf (t : Track (width ls)) : Trees ls := fun u => letter ls (t u)

theorem onto (t : Trees ls) : ∃ s, inputOf ls s = t := by
  let s : Track (width ls) := fun u i => decide (i = t u)
  refine ⟨s,?_⟩
  funext u
  have yes : ∃ i, s u i = true := ⟨t u,by simp [s]⟩
  rw [inputOf,letter,dite_eq_left yes]
  exact of_decide_eq_true yes.choose_spec

def represents (F : FO) (r : RawCost α) :=
  ∀ T b, External.Value F T b ↔ r ((External.raw ls).decode T) b

variable {X : Type 1} {e : X → Store} {n} {z b c : X → Nat}

theorem values {r : RawCost α} {F : FO} (hf : represents ls F r) (cap : Builds e n b) :
    Lang e n (fun x (t : Track (width ls)) => r (rawInput ls (inputOf ls t)) (b x)) := by
  let f (a : Computation.Bits (width ls+1)) := (alphabet ls).read (letter ls (fun i => a i.succ))
  let bit (a : Computation.Bits (width ls+1)) := a 0
  have link : Lang e n (fun _ t => (External.raw ls).decode (fun u => bit (t u)) =
      fun u => f (t u)) := Lang.fixed (decoder f bit (External.raw ls))
  have readValue := (formula (fun _ => Syntax.Parse.inner F) (constant _) cap).map
    (fun a : Computation.Bits (width ls+1) => fun _ => bit a)
  apply ((link.and readValue).ex (constant (width ls))).congr
  intro x t
  have exactAt (T : Addr → Bool) : sat (Syntax.Parse.inner F) (b x)
      (fun u _ => T u) ↔ r ((External.raw ls).decode T) (b x) := by
    have same : env (k := 1) (fun u _ => T u) = (fun u => Syntax.Parse.first (T u)) := by
      funext u i
      cases i with
      | inl v => exact nomatch v
      | inr j =>
        have : j = 0 := by omega
        subst j
        rfl
    rw [sat,same,Syntax.Parse.inner_iff,hf]
  change (∃ T, (External.raw ls).decode T = rawInput ls (inputOf ls t) ∧
    sat (Syntax.Parse.inner F) (b x) (fun u _ => T u)) ↔ _
  constructor
  · rintro ⟨T,eq,h⟩
    rw [← eq]; exact (exactAt T).mp h
  · intro h
    obtain ⟨T,eq⟩ := (External.raw ls).onto (rawInput ls (inputOf ls t))
    exact ⟨T,eq,(exactAt T).mpr (by rwa [eq])⟩

def accepts (z : Nat) := (Projection.DomainCode.decode (width ls) z).aut.accepts

theorem tables (input : Builds e n z) :
    Lang e n (fun x t => accepts ls (z x) (inputOf ls t)) := by
  have h := Projection.DomainCode.unary_comp input
    (Projection.DomainCode.decoded Projection.Effective.input (width ls))
  apply (Lang.inverse h (letter ls)).congr
  intro x t
  rw [← Index.Table.accepts_iff,Index.Table.read_write]
  rfl

def atCap (r : RawCost α) (z b : Nat) :=
  ∀ t, accepts ls z t → r (rawInput ls t) b

def bounded (r : RawCost α) (z : Nat) :=
  ∃ b, atCap ls r z b

def point (r s : RawCost α) (z b c : Nat) :=
  ∀ t, accepts ls z t → s (rawInput ls t) b → r (rawInput ls t) c

def domination (r s : RawCost α) (z : Nat) :=
  ∀ b, ∃ c, point ls r s z b c

def equivalence (r s : RawCost α) (z : Nat) :=
  domination ls r s z ∧ domination ls s r z

variable {r s : RawCost α} {F J : FO}

theorem bounded_sigma (hf : represents ls F r) : SigmaOne (bounded ls r) := by
  refine ⟨fun z _ b => atCap ls r z b,decide3 _ ?_,fun _ => Iff.rfl⟩
  intro Y d m z j b h _ k
  apply (includeTest (tables ls h) (values ls hf k)).congr
  intro y
  constructor
  · intro test t
    obtain ⟨u,rfl⟩ := onto ls t
    exact test u
  · exact fun test u => test _

theorem point_test (hf : represents ls F r) (hj : represents ls J s)
    (h : Builds e n z) (u : Builds e n b) (v : Builds e n c) :
    Judges e n (fun x => point ls r s (z x) (b x) (c x)) := by
  apply (includeTest ((tables ls h).and (values ls hj u)) (values ls hf v)).congr
  intro y
  constructor
  · intro test t a l
    obtain ⟨w,rfl⟩ := onto ls t
    exact test w ⟨a,l⟩
  · exact fun test _ g => test _ g.1 g.2

theorem point_mono (hf : represents ls F r) {i j k l : Nat} (le : k ≤ l)
    (h : point ls r s i j k) : point ls r s i j l := by
  intro t a g
  have p := h t a g
  obtain ⟨T,eq⟩ := (External.raw ls).onto (rawInput ls t)
  rw [← eq,← hf] at p ⊢
  exact Syntax.Parse.Value.mono le p

theorem comparison_pi (hf : represents ls F r) (hj : represents ls J s) :
    PiTwo (domination ls r s) ∧ PiTwo (equivalence ls r s) := by
  refine ⟨⟨_,decide3 _ (fun h u v => point_test ls hf hj h u v),fun _ => Iff.rfl⟩,
    ⟨fun z b c => point ls r s z b c ∧ point ls s r z b c,decide3 _ (fun h u v =>
      (point_test ls hf hj h u v).and (point_test ls hj hf h u v)),?_⟩⟩
  intro i
  constructor
  · rintro ⟨a,d⟩ j
    obtain ⟨c,u⟩ := a j
    obtain ⟨k,v⟩ := d j
    exact ⟨max c k,point_mono ls hf (Nat.le_max_left ..) u,point_mono ls hj (Nat.le_max_right ..) v⟩
  · intro g
    exact ⟨fun b => ⟨_,(g b).choose_spec.1⟩,fun b => ⟨_,(g b).choose_spec.2⟩⟩

end Cost.Computation.Safety
