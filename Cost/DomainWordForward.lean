import Cost.DomainWordEncoding

/-! States of the forward translation name the simulated state, the
letter and their current position in the chosen stem. All side tests
are compiled from the supplied finite generators. -/
namespace Index.Domain.Encoding.WordCode.Forward
open Factor
open Count (Spine)
open Count.Cut (Stock single collect collect_mem)
variable {k l : Nat} (C : Code k l) (A : Machine k)

abbrev Key := Bool × Fin k × A.Q

def path (x : Key A) := C.segment x.1 x.2.1
abbrev State := Σ x : Key A, Fin (path C A x).length

def table : Listing (State C A) :=
  let keys : Listing (Key A) := Listing.bool.prod ((Listing.fin k).prod (.fin _))
  ⟨keys.elems.flatMap fun x => (List.finRange (path C A x).length).map (Sigma.mk x),by
    rintro ⟨x,i⟩
    exact List.mem_flatMap.mpr ⟨x,keys.covers _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩⟩

def current (s : State C A) := (path C A s.1).get s.2

def bank := collect ((table C A).elems.map fun s => single (current C A s).side.gen)

theorem member (s : State C A) : (bank C A).aut.accepts (current C A s).side.tree :=
  collect_mem (List.mem_map.mpr ⟨s,(table C A).covers s,rfl⟩)
    (((current C A s).side.gen.singleton _).mpr rfl)

def allowed (s : State C A) (z : (bank C A).aut.Q) :=
  (bank C A).aut.initial z &&
    subsetTest guidableComplement Limit.trees.adapt (fromState (bank C A).aut z)
      (current C A s).side.gen.aut

theorem allowed_iff (s : State C A) (z : (bank C A).aut.Q) :
    allowed C A s z ↔ (bank C A).aut.initial z ∧ ∀ t,
      (fromState (bank C A).aut z).accepts t → t = (current C A s).side.tree := by
  simp only [allowed,Bool.and_eq_true,subset_iff,Cost.Prefix.Deactivate.Generator.singleton,Fixed.tree]

def Next (s r : State C A) : Prop :=
  if s.2.val+1 < (path C A s.1).length then r.1 = s.1 ∧ r.2.val = s.2.val+1
  else r.1.1 = false ∧ r.2.val = 0 ∧ A.delta s.1.2.1 s.1.2.2 r.1.2.2

instance (s r : State C A) : Decidable (Next C A s r) := by
  unfold Next
  split <;> infer_instance

def machine : Spine l (State C A) where
  states := table C A
  init s := decide (s.1.1 = true ∧ s.2.val = 0 ∧ A.initial s.1.2.2)
  priority s := A.priority s.1.2.2
  side := (bank C A).aut
  act s a d r z :=
    decide (Next C A s r ∧ a = (current C A s).label ∧ d = (current C A s).dir) &&
    allowed C A s z

theorem move_iff (s r : State C A) (f : Count.Layer l) :
    (machine C A).Move s f r ↔ Next C A s r ∧ f = layer (current C A s) := by
  constructor
  · rintro ⟨z,h,t⟩
    have ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨next,lab,dir⟩ := of_decide_eq_true a
    have side := ((allowed_iff C A s z).mp b).2 _ t
    refine ⟨next,?_⟩
    cases f
    simp only [layer] at *
    subst_vars
    rfl
  · rintro ⟨next,rfl⟩
    obtain ⟨z,i,t⟩ := (Count.root_iff ..).mp (member C A s)
    have allow := (allowed_iff C A s z).mpr ⟨i,fun u h => (bank C A).unique _ i _ _ h t⟩
    exact ⟨z,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨next,rfl,rfl⟩,allow⟩,t⟩

def Valid (p : Nat → State C A) (f : Nat → Count.Layer l) :=
  ((p 0).1.1 = true ∧ (p 0).2.val = 0 ∧ A.initial (p 0).1.2.2) ∧
  (∀ i, Next C A (p i) (p (i+1)) ∧ f i = layer (current C A (p i))) ∧
  MaxEven (fun i => A.priority (p i).1.2.2)

theorem traces_iff (f : Nat → Count.Layer l) :
    (machine C A).Traces f ↔ ∃ p, Valid C A p f := by
  unfold Spine.Traces Valid
  apply exists_congr
  intro p
  simp only [move_iff]
  change (decide _ = true ∧ _ ∧ _) ↔ _
  rw [decide_eq_true_eq]
  rfl

end Index.Domain.Encoding.WordCode.Forward
