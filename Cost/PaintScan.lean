import Cost.EdgeTracks
import Cost.Scan

namespace Cost.Prefix.Coloring
open Index Index.Factor
open Profile Cascade
variable {l m r : Nat} (A : Aut m) (view : Fin m → Fin l) (lift : Fin l → Fin m)
  (hit : Fin r → Fin m → Prop)

abbrev Q := (Registers (algebra A.states r) × EventMemory (algebra A.states r)) ×
  Option (Fin (colors A hit)) × Option (Rel A.states r)

def listing : Listing (Q A hit) :=
  .prod (.prod (registerListing _) (eventListing _))
    (.prod (Listing.fin _).option (relations ..).option)

def equal : DecidableEq (Q A hit) := by
  letI : DecidableEq (Registers (algebra A.states r)) := Listing.decFunc (.fin _)
  letI : DecidableEq (EventMemory (algebra A.states r)) := Listing.decFunc (.fin _)
  exact inferInstanceAs (DecidableEq ((_ × _) × _ × _ : Type))

def init : Q A hit := ((initial _,fun _ => none),none,none)

abbrev Track := Paint (l := l) A hit × Edge.Arrows A.states r
def next (s : Q A hit) (x : Track (l := l) A hit) (d : Bool) : Q A hit :=
  let step := eventStep (algebra A.states r) s.1 (x.2 d)
  (step.1,some step.2.1,step.2.2)

def out (s : Q A hit) (k : (eventTypes A hit).Id) : Bool :=
  let (i,c,q) := (eventTypes A hit).read k
  decide (s.2.1 = some c) && (s.2.2.any (fun p => eventTest p q i))

abbrev walk := Reg.scan (init A hit) (next (l := l) A hit)

def trace (s : Nat → Rel A.states r) (n : Nat) : Q A hit :=
  let D := algebra A.states r
  ((scan D s n,eventMemory D s n),color D s n,
    match n with
    | 0 => none
    | j+1 => returnProduct D s j (code D s j))

variable {A view lift hit}
  {t : Addr → Paint (l := l) A hit} {ar : Addr → Edge.Arrows A.states r} {s : InputTree m}

theorem walk_eq (ok : Edge.Sound A view hit s ar) (δ : Word.Ray) (n : Nat) :
    walk A hit (fun u => (t u,ar u)) (Odd.pref δ n) =
      trace A hit (edgeRelation A view s hit δ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold walk at ih ⊢
    rw [Odd.pref_succ,Reg.scan_snoc,ih]
    simp only [next,ok δ n,trace,eventStep_correct]
    rfl

theorem read_event (δ : Word.Ray) (n) (k : (eventTypes A hit).Id) :
    out A hit (trace A hit (edgeRelation A view s hit δ) n) k = true ↔
      let (i,c,q) := (eventTypes A hit).read k
      (profileReturns A view s hit).event c q (hit i) (Odd.pref δ n) := by
  unfold out
  obtain ⟨i,c,q⟩ := (eventTypes A hit).read k
  cases n with
  | zero =>
    simp [trace,color,Odd.pref]
    exact TreeReturns.no_root_event _
  | succ n =>
    dsimp only
    rw [report_event]
    let D := algebra A.states r
    let x := edgeRelation A view s hit δ
    by_cases h : code D x n = c
    · subst c
      simp [trace,color,Option.any,D,x]
      cases returnProduct (algebra A.states r) (edgeRelation A view s hit δ) n
        (code (algebra A.states r) (edgeRelation A view s hit δ) n) <;> simp
    · simp [trace,color,returnProduct,show code (algebra A.states r) (edgeRelation A view s hit δ) n ≠ c from h]

theorem verify (ok : Edge.Sound A view hit (lift ∘ fun a => (t a).1.1) ar) :
    (∀ u, let q := walk A hit (fun a => (t a,ar a)) u
          (t u).2 = q.2.1 ∧ ∀ k, (t u).1.2.1 k = out A hit q k) ↔
    Painted A view lift hit t ∧ Exact A view lift hit t := by
  let v := lift ∘ fun a => (t a).1.1
  let w := walk A hit (fun a => (t a,ar a))
  have col (u : Addr) : (w u).2.1 = (profileReturns A view v hit).color u := by
    obtain ⟨δ,p,_⟩ := covers_address u false
    have e := (congrArg (fun z : Q A hit => z.2.1) (walk_eq (t := t) ok δ u.length)).trans
      ((returnColor_along (A := A) (visible := view) (t := v) (hit := hit) δ u.length).symm)
    rw [p] at e
    exact e
  have ev (u : Addr) (k : (eventTypes A hit).Id) :
      out A hit (w u) k = true ↔
      let (i,c,q) := (eventTypes A hit).read k
      (profileReturns A view v hit).event c q (hit i) u := by
    obtain ⟨δ,p,_⟩ := covers_address u false
    have e := read_event (A := A) (view := view) (s := v) (hit := hit) δ u.length k
    unfold v at e
    rw [← walk_eq (t := t) ok δ u.length,p] at e
    exact e
  constructor
  · intro h
    exact ⟨fun u => (h u).1.trans (col u),fun u k =>
      (Bool.eq_iff_iff.mp ((h u).2 k)).trans (ev u k)⟩
  · rintro ⟨h,g⟩ u
    exact ⟨(h u).trans (col u).symm,fun k =>
      Bool.eq_iff_iff.mpr ((g u k).trans (ev u k).symm)⟩

variable (A view lift hit) [∀ i, DecidablePred (hit i)]

def monitor : Reg (fun t => Painted A view lift hit t ∧ Exact A view lift hit t) := by
  letI : DecidableEq (Q A hit) := equal A hit
  let test := Reg.track (listing A hit) (init A hit) (next (l := l) A hit)
    (Reg.all (fun z : Track (l := l) A hit × Q A hit =>
      z.1.1.2 = z.2.2.1 ∧ ∀ k, z.1.1.1.2.1 k = out A hit z.2 k))
  let good := (Edge.correct A view hit).map (fun z : Track (l := l) A hit => (lift z.1.1.1,z.2))
  refine (Reg.ex (Listing.bool.func (relations A.states r)) (good.and test)).congr ?_
  intro t
  constructor
  · rintro ⟨ar,h,g⟩
    exact (verify (view := view) (lift := lift) (t := t) (ar := ar) h).mp g
  · intro h
    obtain ⟨ar,ok⟩ := Edge.exists_arrows A view hit (lift ∘ fun a => (t a).1.1)
    exact ⟨ar,ok,(verify ok).mpr h⟩

end Cost.Prefix.Coloring
