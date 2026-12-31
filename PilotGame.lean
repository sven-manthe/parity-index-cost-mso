import PilotLists
import Index.Pair.FSolve
import Index.Pair.Solve

/-! A multitape machine for the finite game test. Listings may repeat.
Use the entries of the direction listing as names, so no additional
decidable equality on directions is needed. -/
namespace Pilot.Games
open Index Index.Pair

def number {A : Type} [DecidableEq A] (l : Listing A) (a : A) := (l.code a).val

theorem number_eq {A : Type} [DecidableEq A] (l : Listing A) (a b : A) :
    number l a = number l b ↔ a = b :=
  ⟨fun h => by simpa using congrArg l.read (Fin.ext h : l.code a = l.code b),fun h => h ▸ rfl⟩

def row {A : Type} (l : Listing A) (a : A → Nat) := pack (l.elems.map a)

theorem read_row {A : Type} [DecidableEq A] (l : Listing A) (a : A → Nat) (i : A) :
    priority (row l a) (number l i) = a i := by
  unfold row number
  rw [priority_eq _ _ (by simp),List.getElem_map]
  exact congrArg a (l.read_code i)

variable (F : FiniteGame)
abbrev vertex := number F.vertices
abbrev move := number F.moves
def legalCode := row F.vertices fun v => row F.moves fun u => (F.legal v u).toNat
def nextCode := row F.vertices fun v => row F.moves fun u => row F.dirs fun d =>
  vertex F (F.next v u d)
def prCode (b : Bool) := row F.vertices (F.pr b)

def data (v : F.V) : Store
  | 0 => row F.vertices (vertex F)
  | 1 => row F.moves (move F)
  | 2 => pack ((List.finRange F.dirs.elems.length).map Fin.val)
  | 3 => legalCode F
  | 4 => nextCode F
  | 5 => prCode F false
  | 6 => prCode F true
  | _ => vertex F v

variable {X : Type 1} {e : X → Store} {n : Nat} {G : X → FiniteGame}

structure Given (e : X → Store) (n : Nat) (G : X → FiniteGame) : Prop where
  vs : Builds e n (fun x => row (G x).vertices (vertex (G x)))
  us : Builds e n (fun x => row (G x).moves (move (G x)))
  ds : Builds e n (fun x => pack ((List.finRange (G x).dirs.elems.length).map Fin.val))
  legal : Builds e n (fun x => legalCode (G x))
  next : Builds e n (fun x => nextCode (G x))
  pr : ∀ b, Builds e n (fun x => prCode (G x) b)

theorem Given.lift (t : Given e n G) {Y : Type 1} {d : Y → Store} {m : Nat} {p : Y → X}
    (h : Access e n d m p) : Given d m (fun y => G (p y)) :=
  ⟨h t.vs,h t.us,h t.ds,h t.legal,h t.next,fun b => h (t.pr b)⟩

abbrev Vert (e : X → Store) (n : Nat) (G : X → FiniteGame) (v : ∀ x, (G x).V) :=
  Builds e n (fun x => vertex (G x) (v x))

variable {a b : ∀ x, (G x).V}

theorem size {A : X → Type} {l : ∀ x, Listing (A x)} {enc : ∀ x, A x → Nat}
    (h : Builds e n (fun x => row (l x) (enc x))) :
    Builds e n (fun x => (l x).elems.length) := h.len.congr (by intro; simp [row,len_ok])

theorem pr (t : Given e n G) (v : Vert e n G a) (i : Bool) :
    Builds e n (fun x => (G x).pr i (a x)) :=
  ((t.pr i).atIndex v).congr (by intro; exact read_row ..)

abbrev Response := F.vertices.Id → F.moves.Id → F.dirs.Id
def responseCode (r : Response F) := array (array Fin.val) r
def interpret (r : Response F) : F.Reply := fun v u =>
  F.dirs.read (r (F.vertices.code v) (F.moves.code u))

theorem interpret_onto (r : F.Reply) : ∃ t, interpret F t = r := by
  classical
  refine ⟨fun i j => Classical.choose (F.dirs.onto (r (F.vertices.read i) (F.moves.read j))),?_⟩
  funext v u
  unfold interpret
  exact (Classical.choose_spec (F.dirs.onto _)).trans (by simp)

theorem edge (t : Given e n G) {r : ∀ x, Response (G x)}
    (s : Builds e n (fun x => responseCode _ (r x)))
    (va : Vert e n G a) (vb : Vert e n G b) :
    Tests e n (fun x => (G x).edge (interpret _ (r x)) (a x) (b x)) := by
  apply someTests (fun x => (G x).moves.elems) (fun x => move (G x))
    (fun x u => (G x).legal (a x) u &&
      decide ((G x).next (a x) u (interpret _ (r x) (a x) u) = b x)) t.us
  intro Y d m p h z hz
  apply Tests.both
  · apply (((h t.legal).atIndex (h va)).atIndex hz).congr
    intro
    simp [legalCode,move,vertex,read_row]
  · have ans := ((h s).atIndex (h va)).atIndex hz
    have result := ((((h t.next).atIndex (h va)).atIndex hz).atIndex ans)
    apply (result.equal (h vb)).congr
    intro y
    simp only [nextCode,move,vertex,read_row,responseCode]
    unfold number
    rw [array_read,array_read]
    unfold row
    rw [priority_eq _ _ (by simp),List.getElem_map]
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact number_eq _ _ _


def Edges (e : X → Store) (n : Nat) (G : X → FiniteGame) (E : ∀ x, (G x).Graph) :=
  ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
    ∀ a b, Vert d m (fun y => G (p y)) a → Vert d m (fun y => G (p y)) b →
    Tests d m (fun y => E (p y) (a y) (b y))

theorem Edges.lift {E : ∀ x, (G x).Graph} (t : Edges e n G E)
    {Y : Type 1} {d : Y → Store} {m : Nat} {p : Y → X}
    (h : Access e n d m p) : Edges d m (fun y => G (p y)) (fun y => E (p y)) :=
  fun _ g => t _ (h.comp g)

theorem anyV (t : Given e n G) (f : ∀ x, (G x).V → Bool)
    (stepF : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ z, Vert d m (fun y => G (p y)) z → Tests d m (fun y => f (p y) (z y))) :
    Tests e n (fun x => (G x).vertices.elems.any (f x)) :=
  someTests (fun x => (G x).vertices.elems) (fun _ => vertex _) f t.vs stepF

theorem member {r : ∀ x, (G x).vertices.Id → Bool}
    (s : Builds e n (fun x => array Bool.toNat (r x))) (v : Vert e n G a) :
    Tests e n (fun x => r x ((G x).vertices.code (a x))) :=
  (s.atIndex v).congr (by intro; exact array_read ..)

variable {E : ∀ x, (G x).Graph}

theorem reach (t : Given e n G) (g : Edges e n G E)
    (va : Vert e n G a) (vb : Vert e n G b) :
    Tests e n (fun x => (G x).reach (E x) (a x) (b x)) := by
  let f (x : X) (r : (G x).vertices.Id → Bool) :=
    let S := fun v => r ((G x).vertices.code v)
    ! S (a x) || S (b x) || (G x).vertices.elems.any fun i =>
      S i && (G x).vertices.elems.any fun j => E x i j && ! S j
  have q (x : X) : (G x).reach (E x) (a x) (b x) =
      (Enumeration.functions Listing.bool.elems (G x).vertices.elems.length).all (f x) := by
    simp [FiniteGame.reach,Listing.func,Listing.arr,List.all_map,f,Function.comp_def]
  simp only [q]
  apply everyTest _ (fun _ => array Bool.toNat) f
  · exact arrays (fun _ => Listing.bool.elems) (fun _ => Bool.toNat) (constant _) (size t.vs)
  intro Y d m p h r s
  apply Tests.either
  · exact ((member (G := fun y => G (p y)) (r := r) s (h va)).neg).either
      (member (G := fun y => G (p y)) (r := r) s (h vb))
  apply anyV (t.lift h)
  intro Z c j u hu i hi
  apply Tests.both
  · exact member (r := fun z => r (u z)) (hu s) hi
  apply anyV ((t.lift h).lift hu)
  intro W q k w hw z hz
  apply Tests.both
  · exact g _ (h.comp (hu.comp hw)) _ _ (hw hi) hz
  exact (member (r := fun l => r (u (w l))) (hw (hu s)) hz).neg

theorem pos (t : Given e n G) (g : Edges e n G E)
    (va : Vert e n G a) (vb : Vert e n G b) :
    Tests e n (fun x => (G x).pos (E x) (a x) (b x)) := by
  unfold FiniteGame.pos
  apply anyV t
  intro Y d m p h z hz
  exact (g p h _ _ (h va) hz).both (reach (t.lift h) (g.lift h) hz (h vb))


theorem boolAll {f : X → Bool → Bool} (k : ∀ i, Tests e n (fun x => f x i)) :
    Tests e n (fun x => Listing.bool.elems.all (f x)) := by
  apply (Tests.both (k false) (k true)).congr
  intro
  simp [Listing.bool]

theorem lasso (t : Given e n G) {r : ∀ x, Response (G x)}
    (s : Builds e n (fun x => responseCode _ (r x)))
    {v : ∀ x, (G x).V} (start : Vert e n G v) (va : Vert e n G a) (vb : Vert e n G b) :
    Tests e n (fun x => (G x).lasso (interpret _ (r x)) (v x) (a x) (b x)) := by
  have peak (i) : Builds e n (fun x => (G x).pr i ((G x).peak (a x) (b x) i)) := by
    cases i
    · exact pr t va false
    · exact pr t vb true
  have graph : Edges e n G (fun x => (G x).edge (interpret _ (r x))) :=
    fun p h _ _ l j => edge (t.lift h) (r := fun y => r (p y)) (h s) l j
  have cycle : Edges e n G (fun x => (G x).loopEdge (interpret _ (r x)) (a x) (b x)) := by
    intro Y d m p h i j l u
    unfold FiniteGame.loopEdge
    refine Tests.both (graph p h i j l u) (boolAll ?_)
    exact fun k => (pr (t.lift h) l k).le (h (peak k))
  unfold FiniteGame.lasso
  refine Tests.both (Tests.both (Tests.both (boolAll ?_) (reach t graph start va))
    (pos t cycle va vb)) (pos t cycle vb va)
  exact fun k => (peak k).parity.equal (constant 0)

def us := Enumeration.functions (List.finRange F.dirs.elems.length) F.moves.elems.length
def responses := Enumeration.functions (us F) F.vertices.elems.length

theorem covers (r : Response F) : r ∈ responses F :=
  Enumeration.all_functions (fun _ => Enumeration.all_functions (by simp) _) _

theorem test_eq (v : F.V) :
    F.test v = (responses F).all fun r => F.vertices.elems.any fun a =>
      F.vertices.elems.any fun b => F.lasso (interpret F r) v a b := by
  apply Bool.eq_iff_iff.mpr
  rw [FiniteGame.all_lassos]
  simp only [List.all_eq_true,List.any_eq_true]
  constructor
  · intro h r _
    obtain ⟨a,b,w⟩ := h (interpret F r)
    exact ⟨a,F.vertices.covers a,b,F.vertices.covers b,w⟩
  · intro h r
    obtain ⟨s,rfl⟩ := interpret_onto F r
    obtain ⟨a,_,b,_,w⟩ := h s (covers F s)
    exact ⟨a,b,w⟩

theorem test (t : Given e n G) (v : Vert e n G a) :
    Tests e n (fun x => (G x).test (a x)) := by
  simp only [test_eq]
  apply everyTest _ (fun x => responseCode (G x))
  · exact arrays (fun x => us (G x)) (fun _ => array Fin.val)
      (arrays (fun x => List.finRange (G x).dirs.elems.length) (fun _ => Fin.val)
        t.ds (size t.us)) (size t.vs)
  intro Y d m p h r s
  apply anyV (t.lift h)
  intro Z c j u hu i hi
  apply anyV ((t.lift h).lift hu)
  intro W q k w hw z hz
  exact lasso (((t.lift h).lift hu).lift hw) (r := fun l => r (u (w l)))
    (hw (hu s)) (hw (hu (h v))) (hw hi) hz

abbrev Instance := Σ F : FiniteGame, F.V
def input (x : Instance) := data x.1 x.2

theorem solve : Computes input 8 (fun x => (x.1.test x.2).toNat) := by
  have p (i : Nat) (h : i < 8) := proj (e := input) h
  have t : Given input 8 Sigma.fst :=
    ⟨p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide),p 4 (by decide),
      by intro b; cases b; exact p 5 (by decide); exact p 6 (by decide)⟩
  exact (test t (a := Sigma.snd) (p 7 (by decide))).machine


/-- A single code for all eight columns and the initial vertex. -/
def single (x : Instance) : Store :=
  fun _ => pack ((List.range 8).map (input x))

theorem single_build : Builds single 1 (fun x => (x.1.test x.2).toNat) := by
  have p (i : Nat) (h : i < 8) : Builds single 1 (fun x => input x i) := by
    apply ((proj (e := single) (i := 0) (by decide : 0 < 1)).atIndex (constant i)).congr
    intro x
    unfold single
    rw [priority_eq _ _ (by simpa using h),List.getElem_map,List.getElem_range]
  have t : Given single 1 Sigma.fst :=
    ⟨p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide),p 4 (by decide),
      by intro b; cases b; exact p 5 (by decide); exact p 6 (by decide)⟩
  exact test t (a := Sigma.snd) (p 7 (by decide))

theorem solve_single : Computes single 1 (fun x => (x.1.test x.2).toNat) :=
  single_build.machine

theorem correct (v : F.V) : (F.test v).toNat = 1 ↔ F.game.win F.game.ongoing v := by
  have solved : F.game.Solved F.game.ongoing := by
    apply F.game.solved F.game.ongoing
      (fun i => (0 :: F.vertices.elems.map (F.pr i)).max (by simp) + 1)
    intro q _ _ _ _ i
    exact Nat.lt_succ_of_le (List.le_max_of_mem (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨q,F.vertices.covers q,rfl⟩)))
  rw [← F.test_iff solved]
  cases F.test v <;> simp

/-- A fixed machine, initialized with only a single unary number,
halts with a bit deciding the actual conjunction of parity objectives. -/
theorem decision :
    ∃ (m : Nat) (_ : 1 < m) (program : List Op), ∀ x : Instance, ∃ t : Store,
      Reaches program (0,encode m (Pilot.input single 1 x)) (program.length,encode m t) ∧
      step program (program.length,encode m t) = none ∧ t 1 ≤ 1 ∧
      (t 1 = 1 ↔ x.1.game.win x.1.game.ongoing x.2) := by
  obtain ⟨m,h,p,out⟩ := solve_single
  refine ⟨m,h,p,fun x => ?_⟩
  obtain ⟨t,_,e,path,halt⟩ := out x
  refine ⟨t,path,halt,?_,e ▸ ?_⟩
  · rw [e]; dsimp only; cases x.1.test x.2 <;> decide
  exact correct _ _

end Pilot.Games


#print axioms Pilot.Games.solve_single
#print axioms Pilot.Games.decision
#print axioms Pilot.Games.solve

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Games.solve_single, ``Pilot.Games.decision, ``Pilot.Games.solve] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
