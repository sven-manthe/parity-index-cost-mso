import PilotJoint

/-! Candidates are numbered automata with all priorities in the
target interval. Initial and transition lists are normalized by
reading the corresponding Boolean masks in enumeration order. -/
namespace Pilot.Finite
open Index
open Pilot.Tree.Joint (finite)
open Pilot.Games (Presents row)

private abbrev Step (l k : Nat) := Fin k × Fin l × Fin k × Fin k

private def steps (l k : Nat) : Listing (Step l k) :=
  (Listing.fin k).prod ((Listing.fin l).prod ((Listing.fin k).prod (.fin k)))

private abbrev Data (l k w : Nat) :=
  (Fin k → Bool) × (Fin k → Fin (w+1)) × (Step l k → Bool)

private def records (l k w : Nat) : Listing (Data l k w) :=
  ((Listing.fin k).func .bool).prod
    (((Listing.fin k).func (.fin (w+1))).prod ((steps l k).func .bool))

private def machine {l k w : Nat} (lo : Nat) (r : Data l k w) : Aut l where
  states := k
  initial := r.1
  priority q := lo + (r.2.1 q).val
  delta a q i j := r.2.2 (q,a,i,j)

def candidates (l k lo w : Nat) : List (Table l) :=
  (records l k w).elems.map (fun r => Table.write (machine lo r))

theorem candidate_states {l k lo w} {A : Table l} (h : A ∈ candidates l k lo w) :
    A.states = k := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem sound {l k lo w} {A : Table l} (h : A ∈ candidates l k lo w) :
    A.inside lo w := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
  change (Table.write (machine lo r)).read.inside lo w
  rw [Table.read_write]
  intro q
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left (Nat.le_of_lt_succ (r.2.1 q).isLt) _⟩

theorem complete {l lo w} (A : Table l) (h : A.inside lo w) :
    ∃ B ∈ candidates l A.states lo w, ∀ t, B.accepts t ↔ A.accepts t := by
  let f (q : Fin A.states) : Fin (w+1) :=
    ⟨A.priority.get q - lo,by have := h q; omega⟩
  let r : Data l A.states w :=
    (A.read.initial,f,fun z => A.read.delta z.2.1 z.1 z.2.2.1 z.2.2.2)
  have eq : machine lo r = A.read := by
    have pr : (fun q => lo + (f q).val) = A.priority.get :=
      funext fun q => Nat.add_sub_of_le (h q).1
    simp only [machine,r,pr]
    rfl
  refine ⟨_,List.mem_map.mpr ⟨r,(records ..).covers r,rfl⟩,fun t => ?_⟩
  rw [← Table.accepts_iff,Table.read_write,eq,Table.accepts_iff]

variable {X : Type 1} {e : X → Store} {n : Nat}
private theorem selected {A : X → Type} [∀ x, DecidableEq (A x)]
    {L : ∀ x, Listing (A x)} {name : ∀ x, A x → Nat}
    (vs : Presents e n L name) (f : ∀ x, A x → Bool)
    (test : Builds e n (fun x => row (L x) (fun u => (f x u).toNat))) :
    Listed e n (fun x => ((L x).elems.filter (f x)).map (name x)) := by
  apply (folds (fun x => (L x).elems) name (fun _ => pack)
    (fun x a xs => if f x a then name x a :: xs else xs) (fun _ => [])
    vs.lst (constant 0) (by
      intro Y d m p b z xs v u
      have g := (vs.lift b).get v (b test)
      apply ((g.ite (constant 1) (v.succ.pair u)).add (g.ite (constant 0) u)).congr
      intro y
      cases f (p y) (z y) <;> simp [pack])).congr
  intro x
  congr 1
  dsimp only
  induction (L x).elems with
  | nil => rfl
  | cons a xs ih => cases h : f x a <;> simp [h,ih]


theorem candidate_codes {l k lo w : X → Nat} (a : Builds e n l) (b : Builds e n k)
    (c : Builds e n lo) (d : Builds e n w) :
    Listed e n (fun x => (candidates (l x) (k x) (lo x) (w x)).map table) := by
  have vs := finite b
  have ts : Presents e n (fun x => steps (l x) (k x)) (fun _ => tuple) :=
    vs.prod ((finite a).prod (vs.prod vs))
  have bits : Presents e n (fun _ => Listing.bool) (fun _ => Bool.toNat) :=
    ⟨by intro x i j; cases i <;> cases j <;> simp,constant _⟩
  have recs := (vs.func bits).prod ((vs.func (finite d.succ)).prod (ts.func bits))
  simp only [candidates,List.map_map,Function.comp_def]
  apply maps (fun x => (records (l x) (k x) (w x)).elems) _ _ recs.lst
  intro Y g m p h r t
  have i := t.head
  have q := t.tail.head
  have z := t.tail.tail
  simp only [head,tail,select_pair] at i q z
  have ini := selected (vs.lift h) (fun y => (r y).1) i
  have rel := selected (ts.lift h) (fun y => (r y).2.2) z
  have pr := maps (fun y => List.finRange (k (p y))) (fun _ => Fin.val)
    (fun y v => lo (p y) + ((r y).2.1 v).val) (h vs.lst) (by
      intro Z j o s u v hv
      exact (u (h c)).add (((vs.lift h).lift u).get hv (u q)))
  apply (h a).pair
  apply (h b).pair
  apply ini.pair
  apply Builds.pair _ rel
  apply pr.congr
  intro y
  simp only [Table.write,machine,List.finRange,List.map_ofFn,Function.comp_def,Vector.toList_ofFn]

end Pilot.Finite

#print axioms Pilot.Finite.candidate_states
#print axioms Pilot.Finite.sound
#print axioms Pilot.Finite.complete
#print axioms Pilot.Finite.candidate_codes

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.Finite.candidate_states, ``Pilot.Finite.sound,
                ``Pilot.Finite.complete, ``Pilot.Finite.candidate_codes] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
