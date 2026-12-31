import Cost.PrefixControl

namespace Cost.Prefix.Cascade
open Index Index.Factor
open Index.Factor.Odd (pref)
open Index.Sharp

variable {X : Type} (A : Alg X)

abbrev EventMemory := Fin (size A * size A) → Option A.M

def advanceMemory (mem : EventMemory A) (x : A.M) (current : Fin (size A * size A)) : EventMemory A :=
  fun c => if current < c then none else if current = c then some A.one else (mem c).map (fun p => A.mul p x)

def eventMemory (s : Nat → A.M) : Nat → EventMemory A
  | 0 => fun _ => none
  | n+1 => advanceMemory A (eventMemory s n) (s n) (code A s n)

private def Earlier (s : Nat → A.M) (c : Fin (size A * size A)) (u v : Nat) :=
  u ≤ v ∧ color A s u = some c ∧
    ∀ j, u < j → j ≤ v → ∀ e, color A s j = some e → c < e

theorem memory_correct (s : Nat → A.M) (n : Nat) (c : Fin (size A * size A)) (p : A.M) :
    eventMemory A s n c = some p ↔ ∃ u, Earlier A s c u n ∧ p = product A s u n := by
  induction n generalizing p with
  | zero =>
    change none = some p ↔ _
    simp only [reduceCtorEq,false_iff]
    rintro ⟨u,⟨le,atCut,step⟩,_⟩
    have eq : u = 0 := by omega
    subst u
    cases atCut
  | succ n ih =>
    rw [eventMemory, advanceMemory]
    by_cases smaller : code A s n < c
    · simp only [ite_eq_left smaller,reduceCtorEq,false_iff]
      rintro ⟨u,⟨le,uc,interior⟩,_⟩
      by_cases endEq : u = n+1
      · subst u
        have eq : code A s n = c := Option.some.inj uc
        rw [eq] at smaller
        exact Fin.lt_irrefl _ smaller
      · have opp := interior (n+1) (by omega) (Nat.le_refl _) (code A s n) rfl
        exact Fin.lt_asymm smaller opp
    · rw [ite_eq_right smaller]
      by_cases same : code A s n = c
      · rw [ite_eq_left same]
        constructor
        · intro eq
          exact ⟨n+1,⟨Nat.le_refl _,congrArg some same,fun _ lo hi => by omega⟩,
            (Option.some.inj eq).symm.trans (product_empty A s _).symm⟩
        · rintro ⟨u,⟨le,uc,interior⟩,eq⟩
          have endpoint : u = n+1 := by
            by_cases h : u < n+1
            · have opp := interior _ h (Nat.le_refl _) (code A s n) rfl
              rw [same] at opp
              exact (Fin.lt_irrefl _ opp).elim
            · omega
          subst u
          rw [eq,product_empty]
      · rw [ite_eq_right same]
        have gc : c < code A s n := by
          have nv := Nat.le_of_not_gt (fun h => smaller (Fin.lt_def.mpr h))
          exact Fin.lt_def.mpr (Nat.lt_of_le_of_ne nv (fun eq => same (Fin.ext eq.symm)))
        constructor
        · intro atNext
          obtain ⟨v,hv,mul⟩ := Option.map_eq_some_iff.mp atNext
          obtain ⟨u,⟨le,uc,interior⟩,eq⟩ := (ih v).mp hv
          refine ⟨u,⟨Nat.le.step le,uc,?_⟩,?_⟩
          · intro j lo hi e he
            by_cases endEq : j = n+1
            · subst j
              have eq : code A s n = e := Option.some.inj he
              exact eq ▸ gc
            · exact interior _ lo (by omega) e he
          · rw [← mul,eq,← product_one A s n,product_add A s le (show n ≤ n+1 from Nat.le_succ n)]
        · rintro ⟨u,⟨le,uc,interior⟩,eq⟩
          have old : u ≤ n := by
            by_cases endEq : u = n+1
            · subst u
              have h : code A s n = c := Option.some.inj uc
              exact (same h).elim
            · omega
          have hv := (ih (product A s u n)).mpr
            ⟨u,⟨old,uc,fun j lo hi => interior j lo (Nat.le.step hi)⟩,rfl⟩
          rw [hv,Option.map_some,eq,← product_one A s n,product_add A s old (show n ≤ n+1 from Nat.le_succ n)]

/-- The product accumulated since the preceding cut of this color,
with any number of larger colors between the two occurrences. -/
def returnProduct (s : Nat → A.M) (n : Nat) (c : Fin (size A * size A)) : Option A.M :=
  if code A s n = c then (eventMemory A s n c).map (fun p => A.mul p (s n)) else none

theorem returnProduct_iff (s : Nat → A.M) (n : Nat) (c : Fin (size A * size A)) (p : A.M) :
    returnProduct A s n c = some p ↔
      ∃ u, Return (color A s) c u (n+1) ∧ p = product A s u (n+1) := by
  unfold returnProduct
  by_cases same : code A s n = c
  · rw [ite_eq_left same]
    constructor
    · intro atNext
      obtain ⟨v,hv,mul⟩ := Option.map_eq_some_iff.mp atNext
      obtain ⟨u,⟨le,uc,interior⟩,eq⟩ := (memory_correct A s n c v).mp hv
      refine ⟨u,⟨Nat.lt_succ_of_le le,⟨uc,congrArg some same,?_⟩,?_⟩,?_⟩
      · intro j lo hi e he
        exact Fin.le_of_lt (interior _ lo (by omega) e he)
      · intro j lo hi h
        exact Fin.lt_irrefl _ (interior _ lo (by omega) c h)
      · rw [← mul,eq,← product_one A s n,product_add A s le (show n ≤ n+1 from Nat.le_succ n)]
    · rintro ⟨u,⟨lt,⟨uc,_,group⟩,avoid⟩,eq⟩
      have old : u ≤ n := by omega
      have info : Earlier A s c u n := ⟨old,uc,fun j lo hi e he => by
        have ge := group j lo (by omega) e he
        have ne : c ≠ e := fun same => avoid j lo (by omega) (same.symm ▸ he)
        exact Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Fin.le_def.mp ge) (fun h => ne (Fin.ext h)))⟩
      have hv := (memory_correct A s n c _).mpr ⟨u,info,rfl⟩
      rw [hv,Option.map_some,eq,← product_one A s n,product_add A s old (show n ≤ n+1 from Nat.le_succ n)]
  · simp only [ite_eq_right same,reduceCtorEq,false_iff]
    rintro ⟨u,h,_⟩
    exact same (Option.some.inj h.2.1.2.1)

def eventListing : Listing (EventMemory A) := .arr _ A.elts.option

/-- Finite control which computes the cut color and reports one return
product at a time. -/
def eventStep (q : Registers A × EventMemory A) (x : A.M) :
    (Registers A × EventMemory A) × (Fin (size A * size A) × Option A.M) :=
  let step := regStep A q.1 x
  let c := step.2
  ((step.1,advanceMemory A q.2 x c),(c,(q.2 c).map (fun p => A.mul p x)))

theorem eventStep_correct (s : Nat → A.M) (n : Nat) :
    eventStep A (scan A s n,eventMemory A s n) (s n) =
      ((scan A s (n+1),eventMemory A s (n+1)),
        (code A s n,returnProduct A s n (code A s n))) := by
  simp [eventStep,eventMemory,scan_color,returnProduct,scan]

end Cost.Prefix.Cascade

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)
open Profile

variable {l r : Nat} {A : Aut l} {V : Type} {visible : Fin l → V} {t : InputTree l}
variable {hit : Fin r → Fin l → Prop}

def eventTest (p : Rel n r) (q : Fin n) (i : Fin r) : Bool :=
  (masks r).elems.any (fun m => p.has q m q && m i)

theorem eventTest_iff {p : Rel n r} {q : Fin n} {i : Fin r} :
    eventTest p q i = true ↔ ∃ m, p.has q m q = true ∧ m i = true := by
  simp only [eventTest,List.any_eq_true,Bool.and_eq_true]
  exact ⟨fun ⟨m,_,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨m,(masks r).covers m,h⟩⟩

/-- For the supplied edge relations, each event is reported by a
finite-state test of the return product. -/
theorem report_event {δ : Word.Ray} {n : Nat} {i : Fin r}
    {c : Fin (Cascade.size (algebra A.states r) * Cascade.size (algebra A.states r))}
    {q : A.Q} :
    (profileReturns A visible t hit).event c q (hit i) (pref δ (n+1)) ↔
      ∃ p, Cascade.returnProduct (algebra A.states r) (edgeRelation A visible t hit δ) n c = some p ∧
        eventTest p q i = true := by
  rw [TreeReturns.event_iff]
  have colorEq : (fun j => (profileReturns A visible t hit).color (pref δ j)) =
      Cascade.color (algebra A.states r) (edgeRelation A visible t hit δ) :=
    funext (returnColor_along δ)
  rw [colorEq]
  simp only [IsEvent,eventTest_iff]
  constructor
  · rintro ⟨u,ret,loop⟩
    obtain ⟨m,h,mark⟩ := (loop_product (Nat.le_of_lt ret.1) q i).mp loop
    exact ⟨_,(Cascade.returnProduct_iff (algebra A.states r) _ n c _).mpr ⟨u,ret,rfl⟩,m,h,mark⟩
  · rintro ⟨p,hp,m,h,mark⟩
    obtain ⟨u,ret,eq⟩ := (Cascade.returnProduct_iff (algebra A.states r) _ n c p).mp hp
    rw [eq] at h
    exact ⟨u,ret,(loop_product (Nat.le_of_lt ret.1) q i).mpr ⟨m,h,mark⟩⟩

end Cost.Prefix
