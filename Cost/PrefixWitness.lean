import Cost.Paint

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

namespace Witness

/-- A direction at each node on the selected branch, and none off it. -/
def Tracks (x : Addr → Option Bool) :=
  x [] ≠ none ∧ ∀ u d, x (u++[d]) ≠ none ↔ x u = some d

theorem tracks_iff (x : Addr → Option Bool) :
    Tracks x ↔ ∃ δ : Word.Ray, ∀ u, x u = if u = pref δ u.length then some (δ u.length) else none := by
  classical
  constructor
  · intro h
    let a : Nat → Addr := Nat.rec [] (fun _ u => u++[(x u).getD false])
    let δ i := (x (a i)).getD false
    have addr (i) : pref δ i = a i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Odd.pref_succ,ih]
    have active (i) : x (pref δ i) = some (δ i) := by
      induction i with
      | zero =>
        change x [] = some ((x []).getD false)
        cases z : x [] with
        | none => exact (h.1 z).elim
        | some v => simp
      | succ i ih =>
        have neq := (h.2 (pref δ i) (δ i)).mpr ih
        rw [← Odd.pref_succ] at neq
        have eq : δ (i+1) = (x (pref δ (i+1))).getD false := by symm; rw [addr]
        cases e : x (pref δ (i+1)) with
        | none => exact (neq e).elim
        | some v => simp [eq,e]
    refine ⟨δ,?_⟩
    intro u
    induction u using Labeling.snocInd with
    | nil => simpa [pref] using active 0
    | snoc u d ih =>
      by_cases good : u++[d] = pref δ (u++[d]).length
      · rw [ite_eq_left good]
        have h := active (u++[d]).length
        rwa [← good] at h
      · rw [ite_eq_right good]
        apply Classical.byContradiction
        intro e
        have dir := (h.2 u d).mp e
        by_cases on : u = pref δ u.length
        · rw [ite_eq_left on] at ih
          have same := Option.some.inj (dir.symm.trans ih)
          apply good
          rw [show (u++[d]).length = u.length+1 by simp,Odd.pref_succ]
          exact (congrArg (fun a => a++[d]) on).trans (congrArg (fun b => pref δ u.length ++ [b]) same)
        · rw [ite_eq_right on] at ih
          rw [ih] at dir
          cases dir
  · rintro ⟨δ,h⟩
    refine ⟨by simp [h [],pref],fun u d => ?_⟩
    rw [h u,h (u++[d]),show (u++[d]).length = u.length+1 by simp,Odd.pref_succ]
    have eq : u++[d] = pref δ u.length ++ [δ u.length] ↔ u = pref δ u.length ∧ d = δ u.length := by
      constructor
      · intro same
        have pairs := List.append_inj same (by simp)
        exact ⟨pairs.1,by simpa using pairs.2⟩
      · rintro ⟨a,b⟩
        rw [b]
        exact congrArg (fun v => v++[δ u.length]) a
    by_cases on : u = pref δ u.length
    · rw [ite_eq_left on]
      by_cases dEq : d = δ u.length
      · rw [ite_eq_left (eq.mpr ⟨on,dEq⟩),dEq]
        simp
      · rw [ite_eq_right (fun h => dEq (eq.mp h).2)]
        exact ⟨fun h => (h rfl).elim,fun h => (dEq (Option.some.inj h).symm).elim⟩
    · rw [ite_eq_right on,ite_eq_right (fun h => on (eq.mp h).1)]
      exact ⟨fun h => (h rfl).elim,fun h => nomatch h⟩

theorem prefix_child (x u : Addr) (d : Bool) : x <+: u++[d] ↔ x <+: u ∨ x = u++[d] := by
  constructor
  · intro h
    by_cases le : x.length ≤ u.length
    · exact .inl (Interval.prefix_order h (List.prefix_append _ _) le)
    · exact .inr (h.eq_of_length (by have := h.length_le; simp at *; omega))
  · rintro (p | rfl)
    · exact p.trans (List.prefix_append _ _)
    · exact List.prefix_refl _

def Cones (pin cone : Addr → Bool) :=
  cone [] = pin [] ∧ ∀ u d, cone (u++[d]) = (cone u || pin (u++[d]))

theorem cones_iff (p : Addr) (cone : Addr → Bool) :
    Cones (Reg.pin p) cone ↔ ∀ u, cone u = true ↔ p <+: u := by
  constructor
  · intro h u
    induction u using Labeling.snocInd with
    | nil => rw [h.1,Reg.pin_iff]; simp
    | snoc u d ih => rw [h.2,Bool.or_eq_true,ih,Reg.pin_iff,prefix_child,eq_comm (a := u++[d])]
  · intro h
    refine ⟨Bool.eq_iff_iff.mpr (by rw [h,Reg.pin_iff]; simp),fun u d =>
      Bool.eq_iff_iff.mpr (by rw [h,Bool.or_eq_true,h,Reg.pin_iff,prefix_child,eq_comm (a := u++[d])])⟩

variable {l m r : Nat} (A : Aut m) (view : Fin m → Fin l) (lift : Fin l → Fin m)
  (hit : Fin r → Fin m → Prop)

/-- Point indices are start, first return, first mark, second mark, end. -/
abbrev Points := Fin 5 → Bool
abbrev Lane := Option Bool × (Fin (colors A hit) × A.Q) × Points × Points
abbrev Label := Paint (l := l) A hit × (Fin m × A.Q × (Fin r → Lane A hit))

def lanes : Listing (Lane A hit) :=
  .prod Listing.bool.option (.prod (.prod (.fin _) (.fin _)) (.prod (.arr 5 .bool) (.arr 5 .bool)))

def witnesses : Listing (Fin m × A.Q × (Fin r → Lane A hit)) :=
  .prod (.fin _) (.prod (.fin _) (.arr r (lanes A hit)))

variable {A hit}

def lane (x : Label (l := l) A hit) (i : Fin r) : Lane A hit := x.2.2.2 i
def dir (x : Label (l := l) A hit) (i : Fin r) := (lane x i).1
def key (x : Label (l := l) A hit) (i : Fin r) := (lane x i).2.1
def pin (x : Label (l := l) A hit) (i : Fin r) := (lane x i).2.2.1
def cone (x : Label (l := l) A hit) (i : Fin r) := (lane x i).2.2.2

def evt (x : Label (l := l) A hit) (i : Fin r) :=
  x.1.1.2.1 ((eventTypes A hit).code (i,(key x i).1,(key x i).2))
def marked (x : Label (l := l) A hit) (i : Fin r) :=
  x.1.1.2.2 ((eventTypes A hit).code (i,(key x i).1,(key x i).2))

def source (x : Label (l := l) A hit) (i : Fin r) :=
  dir x i ≠ none ∧ cone x i 0 = true ∧ cone x i 4 = false

def rootRule (x : Label (l := l) A hit) :=
  A.initial x.2.2.1 = true ∧ ∀ i, dir x i ≠ none ∧ cone x i = pin x i

def edgesRule (x : Label (l := l) A hit) (d : Bool) (y : Label (l := l) A hit) :=
  ∀ i, (dir y i ≠ none ↔ dir x i = some d) ∧ key y i = key x i ∧
    ∀ j, cone y i j = (cone x i j || pin y i j)

def runRule (x y z : Label (l := l) A hit) := A.delta x.2.1 x.2.2.1 y.2.2.1 z.2.2.1 = true

def pointRule (x : Label (l := l) A hit) (i : Fin r) :=
  (∀ j, pin x i j = true → dir x i ≠ none) ∧
  (pin x i 0 = true → x.1.2 = some (key x i).1 ∧ x.2.2.1 = (key x i).2) ∧
  (pin x i 1 = true → cone x i 0 = true ∧ pin x i 0 = false ∧
    x.1.2 = some (key x i).1 ∧ evt x i = true) ∧
  (pin x i 2 = true → cone x i 0 = true ∧ pin x i 0 = false ∧ marked x i = true) ∧
  (pin x i 3 = true → cone x i 2 = true ∧ pin x i 2 = false ∧ marked x i = true) ∧
  (pin x i 4 = true → cone x i 1 = true ∧ cone x i 3 = true ∧
    x.1.2 = some (key x i).1 ∧ x.2.2.1 = (key x i).2) ∧
  (source x i → (x.1.2.map (fun e => decide ((key x i).1 ≤ e))).getD true = true) ∧
  (dir x i ≠ none → cone x i 0 = true → pin x i 0 = false → cone x i 1 = false →
    x.1.2 ≠ some (key x i).1) ∧
  (source x i → ∀ j, (source x j → i=j) ∧ (dir x j ≠ none → dir x i = dir x j))

def localRule (view : Fin m → Fin l) (lift : Fin l → Fin m) (x : Label (l := l) A hit) :=
  view x.2.1 = view (lift x.1.1.1) ∧ ∀ i, pointRule x i

def Cert (view : Fin m → Fin l) (lift : Fin l → Fin m) (t : Addr → Label (l := l) A hit) :=
  (rootRule (t [])) ∧ (∀ a b, edgesRule (t a) b (t (a++[b]))) ∧
  (∀ a, runRule (t a) (t (a++[false])) (t (a++[true]))) ∧
  (∀ a, localRule view lift (t a)) ∧
  (∀ δ : Word.Ray, MaxEven (fun j => A.priority ((t (pref δ j)).2.2.1))) ∧
  ∀ i j, ∃ u, (fun a => pin (t a) i j) = Reg.pin u

set_option maxSynthPendingDepth 128 in
set_option synthInstance.maxSize 4096 in
def certificateReg (A : Aut m) (view : Fin m → Fin l) (lift : Fin l → Fin m) (hit : Fin r → Fin m → Prop) :
    Reg (Cert (A := A) (hit := hit) view lift) := by
  letI : DecidablePred (rootRule (l := l) (A := A) (hit := hit)) := fun x => by
    unfold rootRule dir cone pin lane
    infer_instance
  letI (x : Label (l := l) A hit) (d : Bool) : DecidablePred (edgesRule x d) := fun y => by
    unfold edgesRule dir key cone pin lane
    infer_instance
  letI (x y : Label (l := l) A hit) : DecidablePred (runRule x y) := fun z => by
    unfold runRule
    infer_instance
  letI : DecidablePred (localRule (A := A) (hit := hit) view lift) := fun x => by
    unfold localRule pointRule evt marked source dir key cone pin lane
    infer_instance
  let single := Reg.every ((Listing.fin r).prod (.fin 5))
    (p := fun ij (t : Addr → Label (l := l) A hit) => ∃ a, (fun u => pin (t u) ij.1 ij.2) = Reg.pin a)
    (fun ij => Reg.one (fun x => pin x ij.1 ij.2))
  refine (Reg.top (rootRule (l := l)) |>.and (Reg.edge edgesRule |>.and (Reg.triple runRule |>.and
    (Reg.all (localRule view lift) |>.and (Reg.fair (fun x => A.priority x.2.2.1) |>.and single))))).congr ?_
  intro t
  exact and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ =>
    and_congr_right (fun _ => and_congr_right (fun _ => ⟨fun h i j => h (i,j),fun h p => h p.1 p.2⟩)))))


variable {l m r : Nat} {A : Aut m} {view : Fin m → Fin l} {lift : Fin l → Fin m}
variable {hit : Fin r → Fin m → Prop}

theorem certificate_sound {p : Addr → Paint (l := l) A hit}
    {x : Addr → Fin m × A.Q × (Fin r → Lane A hit)}
    (painted : Painted A view lift hit p) (exactEvents : Exact A view lift hit p)
    (cert : Cert view lift (fun u => (p u,x u))) : Wanted A view lift hit p := by
  let t (a : Addr) := (p a,x a)
  obtain ⟨start,edge,run,localTest,fair,allPoints⟩ := cert
  obtain ⟨ray,raySpec⟩ := Classical.axiomOfChoice (fun i =>
    (tracks_iff (fun a => dir (t a) i)).mp
      ⟨(start.2 i).1,fun a d => (edge a d i).1⟩)
  obtain ⟨pt,hpt⟩ := Classical.axiomOfChoice (fun i => Classical.axiomOfChoice (allPoints i))
  have pinned (i j a) : pin (t a) i j = true ↔ a = pt i j := by
    have eq := congrFun (hpt i j) a
    rw [eq,Reg.pin_iff]
  have noPin (i j a) : pin (t a) i j = false ↔ a ≠ pt i j :=
    Bool.eq_false_iff.trans (not_congr (pinned i j a))
  have inCone (i j a) : cone (t a) i j = true ↔ pt i j <+: a := by
    apply (cones_iff (pt i j) _).mp _ a
    rw [← hpt i j]
    exact ⟨congrFun (start.2 i).2 j,fun a d => (edge a d i).2.2 j⟩
  have keySame (i a) : key (t a) i = key (t []) i := by
    induction a using Labeling.snocInd with
    | nil => rfl
    | snoc a d ih => exact ((edge a d i).2.1).trans ih
  have active (i n) : dir (t (pref (ray i) n)) i = some (ray i n) := by
    simp [raySpec i]
  have onRay (i a) (on : dir (t a) i ≠ none) : a = pref (ray i) a.length := by
    by_cases h : a = pref (ray i) a.length
    · exact h
    · exact (on (by rw [raySpec i,ite_eq_right h])).elim
  have ptRay (i j) : pt i j = pref (ray i) (pt i j).length :=
    onRay i _ ((localTest (pt i j)).2 i |>.1 j ((pinned i j _).mpr rfl))
  let cut i j := (pt i j).length
  have inc (i j n) : cone (t (pref (ray i) n)) i j = true ↔ cut i j ≤ n := by
    rw [inCone,ptRay i j]
    exact ⟨fun h => by simpa [cut] using h.length_le,fun h => Interval.pref_prefix _ h⟩
  have pinCut (i j n) : pin (t (pref (ray i) n)) i j = true ↔ n = cut i j := by
    rw [pinned,ptRay i j]
    exact ⟨fun h => by simpa [cut] using congrArg List.length h,fun h => congrArg (pref (ray i)) h⟩
  have src (i n) : source (t (pref (ray i) n)) i ↔ cut i 0 ≤ n ∧ n < cut i 4 := by
    simp [source,active,inc,Bool.eq_false_iff,Nat.not_le]
  have atPoint (i j) : pin (t (pref (ray i) (cut i j))) i j = true := (pinCut i j _).mpr rfl
  have pStart (i) := ((localTest (pref (ray i) (cut i 0))).2 i).2.1 (atPoint i 0)
  have pFirst (i) := ((localTest (pref (ray i) (cut i 1))).2 i).2.2.1 (atPoint i 1)
  have pMark1 (i) := ((localTest (pref (ray i) (cut i 2))).2 i).2.2.2.1 (atPoint i 2)
  have pMark2 (i) := ((localTest (pref (ray i) (cut i 3))).2 i).2.2.2.2.1 (atPoint i 3)
  have pEnd (i) := ((localTest (pref (ray i) (cut i 4))).2 i).2.2.2.2.2.1 (atPoint i 4)
  have firstGt i : cut i 0 < cut i 1 := Nat.lt_of_le_of_ne ((inc i 0 _).mp (pFirst i).1)
    (fun eq => Bool.noConfusion ((pFirst i).2.1.symm.trans ((pinCut i 0 _).mpr eq.symm)))
  have firstLe i : cut i 1 ≤ cut i 4 := (inc i 1 _).mp (pEnd i).1
  let I i : Interval := ⟨ray i,cut i 0,cut i 4,Nat.lt_of_lt_of_le (firstGt i) (firstLe i)⟩
  let colorN i j := (profileReturns A view (lift ∘ fun a => (p a).1.1) hit).color (pref (ray i) j)
  let c i := (key (t []) i).1
  let q i := (key (t []) i).2
  have cStart i : colorN i (cut i 0) = some (c i) := by
    change (profileReturns A view (lift ∘ fun a => (p a).1.1) hit).color (pref (ray i) (cut i 0)) = some (c i)
    rw [← painted (pref (ray i) (cut i 0))]
    have h := (pStart i).1
    change (p (pref (ray i) (cut i 0))).2 = some (key (t (pref (ray i) (cut i 0))) i).1 at h
    simpa only [keySame] using h
  have cFirst i : colorN i (cut i 1) = some (c i) := by
    change (profileReturns A view (lift ∘ fun a => (p a).1.1) hit).color (pref (ray i) (cut i 1)) = some (c i)
    rw [← painted (pref (ray i) (cut i 1))]
    have h := (pFirst i).2.2.1
    change (p (pref (ray i) (cut i 1))).2 = some (key (t (pref (ray i) (cut i 1))) i).1 at h
    simpa only [keySame] using h
  have cEnd i : colorN i (cut i 4) = some (c i) := by
    change (profileReturns A view (lift ∘ fun a => (p a).1.1) hit).color (pref (ray i) (cut i 4)) = some (c i)
    rw [← painted (pref (ray i) (cut i 4))]
    have h := (pEnd i).2.2.1
    change (p (pref (ray i) (cut i 4))).2 = some (key (t (pref (ray i) (cut i 4))) i).1 at h
    simpa only [keySame] using h
  have group i : Group (colorN i) (c i) (cut i 0) (cut i 4) := by
    refine ⟨cStart i,cEnd i,?_⟩
    intro j lo hi e he
    have h := ((localTest (pref (ray i) j)).2 i).2.2.2.2.2.2.1 ((src i j).mpr ⟨by omega,hi⟩)
    have col : (t (pref (ray i) j)).1.2 = some e := (painted _).trans he
    rw [col,keySame] at h
    exact of_decide_eq_true h
  have ret i : Return (colorN i) (c i) (cut i 0) (cut i 1) := by
    refine ⟨firstGt i,(group i).left (cFirst i) (firstLe i),?_⟩
    intro j lo hi eq
    have no := ((localTest (pref (ray i) j)).2 i).2.2.2.2.2.2.2.1
      (by rw [active]; simp) ((inc i 0 j).mpr (by omega))
      (Bool.eq_false_iff.mpr (fun h => by have := (pinCut i 0 j).mp h; omega))
      (Bool.eq_false_iff.mpr (fun h => by have := (inc i 1 j).mp h; omega))
    rw [keySame] at no
    exact no ((painted _).trans eq)
  refine ⟨fun a => (x a).1,fun a => (x a).2.1,fun a => ((localTest a).1).symm,
    ⟨⟨start.1,run⟩,fair⟩,I,?_,?_,?_⟩
  · intro i j k lo hi agree
    have h := ((localTest (pref (ray i) k)).2 i).2.2.2.2.2.2.2.2
      ((src i k).mpr ⟨lo,hi⟩) j
    have same := h.2 (by rw [agree,active]; simp)
    rw [active,agree,active] at same
    exact Option.some.inj same
  · intro i j k lo hi jl jh agree
    have h := ((localTest (pref (ray i) k)).2 i).2.2.2.2.2.2.2.2
      ((src i k).mpr ⟨lo,hi⟩) j
    exact h.1 (agree.symm ▸ (src j k).mpr ⟨jl,jh⟩)
  · intro i
    have qs : (x (pref (ray i) (cut i 0))).2.1 = q i := by
      simpa [q,t,keySame] using (pStart i).2
    have qe : (x (pref (ray i) (cut i 4))).2.1 = q i := by
      simpa [q,t,keySame] using (pEnd i).2.2.2
    refine ⟨c i,group i,qs.trans qe.symm,⟨cut i 1,firstLe i,ret i,?_⟩,
      cut i 2,cut i 3,?_,?_,(inc i 3 _).mp (pEnd i).2.1,?_,?_⟩
    · change Loop view (lift ∘ fun a => (p a).1.1) (ray i) (cut i 0) (cut i 1)
        (x (pref (ray i) (cut i 0))).2.1 (hit i)
      rw [qs]
      have h := (pFirst i).2.2.2
      unfold evt at h
      rw [keySame] at h
      let a := pref (ray i) (cut i 1)
      let k := (eventTypes A hit).code (i,c i,q i)
      let R := profileReturns A view (lift ∘ fun a => (p a).1.1) hit
      have actual : (p a).1.2.1 k = true ↔
          R.event (((eventTypes A hit).read k).2.1) (((eventTypes A hit).read k).2.2)
            (hit ((eventTypes A hit).read k).1) a := exactEvents a k
      have decoded : (eventTypes A hit).read k = (i,c i,q i) := Listing.read_code _ _
      rw [decoded] at actual
      have event : R.event (c i) (q i) (hit i) a := actual.mp h
      obtain ⟨u,firstRet,loop⟩ := (TreeReturns.event_iff _ (δ := ray i)).mp event
      rwa [firstRet.start_unique (ret i)] at loop
    · have a := (inc i 0 _).mp (pMark1 i).1
      have neq := (noPin i 0 _).mp (pMark1 i).2.1
      exact Nat.lt_of_le_of_ne a (fun eq => neq ((pinned i 0 _).mp ((pinCut i 0 _).mpr eq.symm)))
    · have a := (inc i 2 _).mp (pMark2 i).1
      have neq := (noPin i 2 _).mp (pMark2 i).2.1
      exact Nat.lt_of_le_of_ne a (fun eq => neq ((pinned i 2 _).mp ((pinCut i 2 _).mpr eq.symm)))
    · have h := (pMark1 i).2.2
      unfold marked at h
      rw [keySame] at h
      simpa [I,labelsToMark,qs,c,q,t] using h
    · have h := (pMark2 i).2.2
      unfold marked at h
      rw [keySame] at h
      simpa [I,labelsToMark,qs,c,q,t] using h

theorem certificate_complete {p : Addr → Paint (l := l) A hit}
    (painted : Painted A view lift hit p) (exactEvents : Exact A view lift hit p)
    (witness : Wanted A view lift hit p) :
    ∃ x : Addr → Fin m × A.Q × (Fin r → Lane A hit), Cert view lift (fun u => (p u,x u)) := by
  classical
  obtain ⟨s,ρ,visible,accept,I,free,disj,passes⟩ := witness
  let R := profileReturns A view (lift ∘ fun a => (p a).1.1) hit
  let colorN i j := R.color (pref (I i).ray j)
  let q i := ρ (pref (I i).ray (I i).lo)
  let M := labelsToMark A hit (fun a => (p a).1.2.2)
  have ex (i : Fin r) : ∃ c f a b,
      Group (colorN i) c (I i).lo (I i).hi ∧
        q i = ρ (pref (I i).ray (I i).hi) ∧ f ≤ (I i).hi ∧
        Return (colorN i) c (I i).lo f ∧
        Loop view (lift ∘ fun a => (p a).1.1) (I i).ray (I i).lo f (q i) (hit i) ∧
        (I i).lo < a ∧ a < b ∧ b ≤ (I i).hi ∧
        M i c (q i) (pref (I i).ray a) ∧ M i c (q i) (pref (I i).ray b) := by
    obtain ⟨c,group,endState,⟨f,high,ret,loop⟩,a,b,la,ab,bh,m1,m2⟩ := passes i
    exact ⟨c,f,a,b,group,endState,high,ret,loop,la,ab,bh,m1,m2⟩
  obtain ⟨c,ec⟩ := Classical.axiomOfChoice ex
  obtain ⟨f,ef⟩ := Classical.axiomOfChoice ec
  obtain ⟨a,ea⟩ := Classical.axiomOfChoice ef
  obtain ⟨b,eb⟩ := Classical.axiomOfChoice ea
  have group i := (eb i).1
  have endState i := (eb i).2.1
  have fEnd i := (eb i).2.2.1
  have ret i := (eb i).2.2.2.1
  have loop i := (eb i).2.2.2.2.1
  have la i := (eb i).2.2.2.2.2.1
  have ab i := (eb i).2.2.2.2.2.2.1
  have be i := (eb i).2.2.2.2.2.2.2.1
  have m1 i := (eb i).2.2.2.2.2.2.2.2.1
  have m2 i := (eb i).2.2.2.2.2.2.2.2.2
  let cut (i : Fin r) (j : Fin 5) : Nat :=
    if j=0 then (I i).lo else if j=1 then f i else if j=2 then a i else if j=3 then b i else (I i).hi
  have c0 i : cut i 0 = (I i).lo := by simp [cut]
  have c1 i : cut i 1 = f i := by simp [cut]
  have c2 i : cut i 2 = a i := by simp [cut]
  have c3 i : cut i 3 = b i := by simp [cut]
  have c4 i : cut i 4 = (I i).hi := by simp [cut]
  let pt i j := pref (I i).ray (cut i j)
  let on (i : Fin r) (u : Addr) := u = pref (I i).ray u.length
  let lane (i : Fin r) (u : Addr) : Lane A hit :=
    (if on i u then some ((I i).ray u.length) else none,(c i,q i),
      fun j => Reg.pin (pt i j) u, fun j => decide (pt i j <+: u))
  let x u := (s u,ρ u,fun i => lane i u)
  let t (u : Addr) : Label (l := l) A hit := (p u,x u)
  have tr i : Tracks (fun u => dir (t u) i) :=
    (tracks_iff _).mpr ⟨(I i).ray,fun _ => rfl⟩
  have pinned i j u : pin (t u) i j = true ↔ u = pt i j := Reg.pin_iff
  have noPin i j u : pin (t u) i j = false ↔ u ≠ pt i j :=
    Bool.eq_false_iff.trans (not_congr (pinned i j u))
  have inCone i j u : cone (t u) i j = true ↔ pt i j <+: u := Iff.of_eq decide_eq_true_eq
  have offCone i j u : cone (t u) i j = false ↔ ¬ pt i j <+: u :=
    Bool.eq_false_iff.trans (not_congr (inCone i j u))
  have allCones i j : Cones (Reg.pin (pt i j)) (fun u => cone (t u) i j) :=
    (cones_iff _ _).mpr (inCone i j)
  have isOn i u : dir (t u) i ≠ none ↔ on i u := by
    change (if on i u then some ((I i).ray u.length) else none) ≠ none ↔ _
    by_cases h : on i u <;> simp [h]
  have onPt i j : on i (pt i j) := by simp [on,pt]
  have dirOn i u (h : on i u) : dir (t u) i = some ((I i).ray u.length) := ite_eq_left h
  have coneDepth i j u (h : on i u) : cone (t u) i j = true ↔ cut i j ≤ u.length := by
    rw [inCone]
    change pref (I i).ray (cut i j) <+: u ↔ _
    exact ⟨fun h => by simpa using h.length_le,fun le => h.symm ▸ Interval.pref_prefix _ le⟩
  have src i u : source (t u) i ↔ on i u ∧ (I i).lo ≤ u.length ∧ u.length < (I i).hi := by
    unfold source
    rw [isOn]
    exact and_congr_right (fun h => by
      simp only [coneDepth i 0 u h,Bool.eq_false_iff,Ne,coneDepth i 4 u h,c0,c4,Nat.not_le])
  have onLength i j : (pt i j).length = cut i j := by simp [pt]
  have pinFalse i j k (ne : cut i j ≠ cut i k) : pin (t (pt i j)) i k = false :=
    (noPin i k _).mpr (fun eq => ne (by simpa only [onLength] using congrArg List.length eq))
  have atPt i (j : Fin 5) : (t (pt i j)).1.2 = colorN i (cut i j) := painted _
  have foo (i : Fin r) : evt (t (pt i 1)) i = true := by
    have event : R.event (c i) (q i) (hit i) (pt i 1) := by
      rw [show pt i 1 = pref (I i).ray (f i) by simp [pt,c1],TreeReturns.event_iff]
      exact ⟨(I i).lo,ret i,loop i⟩
    let k := (eventTypes A hit).code (i,c i,q i)
    have computed : (p (pt i 1)).1.2.1 k = true ↔
        R.event ((eventTypes A hit).read k).2.1 ((eventTypes A hit).read k).2.2
          (hit ((eventTypes A hit).read k).1) (pt i 1) := exactEvents _ _
    have decoded : (eventTypes A hit).read k = (i,c i,q i) := Listing.read_code _ _
    rw [decoded] at computed
    exact computed.mpr event
  refine ⟨x,⟨accept.1.1,fun i => ⟨(tr i).1,funext fun j => (allCones i j).1⟩⟩,
    fun u d i => ⟨(tr i).2 u d,rfl,fun j => (allCones i j).2 u d⟩,accept.1.2,?_,accept.2,
    fun i j => ⟨pt i j,rfl⟩⟩
  intro u
  refine ⟨(visible u).symm,fun i => ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j h
    rw [(pinned i j u).mp h]
    exact (isOn i _).mpr (onPt i j)
  · intro h
    have eq := (pinned i 0 u).mp h
    subst u
    change (p (pt i 0)).2 = some (c i) ∧ ρ (pt i 0) = q i
    exact ⟨(atPt i 0).trans (by simpa only [c0] using (group i).1),by simp only [pt,c0,q]⟩
  · intro h
    have eq := (pinned i 1 u).mp h
    subst u
    have lt := (ret i).1
    exact ⟨(coneDepth i 0 _ (onPt i 1)).mpr (by rw [onLength,c0,c1]; omega),
      pinFalse i 1 0 (by rw [c1,c0]; omega),
      (show (p (pt i 1)).2 = some (c i) from (atPt i 1).trans
        (by simpa only [c1] using (ret i).2.1.2.1)),foo i⟩
  · intro h
    have eq := (pinned i 2 u).mp h
    subst u
    have lt := la i
    exact ⟨(coneDepth i 0 _ (onPt i 2)).mpr (by rw [onLength,c0,c2]; omega),
      pinFalse i 2 0 (by rw [c2,c0]; omega),by change M i (c i) (q i) (pt i 2); simpa only [pt,c2] using m1 i⟩
  · intro h
    have eq := (pinned i 3 u).mp h
    subst u
    have lt := ab i
    exact ⟨(coneDepth i 2 _ (onPt i 3)).mpr (by rw [onLength,c2,c3]; omega),
      pinFalse i 3 2 (by rw [c3,c2]; omega),by change M i (c i) (q i) (pt i 3); simpa only [pt,c3] using m2 i⟩
  · intro h
    have eq := (pinned i 4 u).mp h
    subst u
    exact ⟨(coneDepth i 1 _ (onPt i 4)).mpr (by rw [onLength,c1,c4]; exact fEnd i),
      (coneDepth i 3 _ (onPt i 4)).mpr (by rw [onLength,c3,c4]; exact be i),
      (show (p (pt i 4)).2 = some (c i) from (atPt i 4).trans
        (by simpa only [c4] using (group i).2.1)),
      by change ρ (pt i 4) = q i; simpa only [pt,c4] using (endState i).symm⟩
  · intro h
    obtain ⟨on,lo,hi⟩ := (src i u).mp h
    cases col : (t u).1.2 with
    | none => rfl
    | some e =>
      change decide (c i ≤ e) = true
      apply decide_eq_true
      have actual : colorN i u.length = some e := by
        change R.color (pref (I i).ray u.length) = some e
        rw [← on]
        exact (painted u).symm.trans col
      by_cases eq : u.length = (I i).lo
      · rw [eq,(group i).1] at actual
        exact Fin.le_of_eq (Option.some.inj actual)
      · exact (group i).2.2 _ (by omega) hi _ actual
  · intro tracked left notStart beforeFirst eq
    have on := (isOn i u).mp tracked
    have lo := (coneDepth i 0 u on).mp left
    have hi : u.length < f i := Nat.lt_of_not_ge (fun h =>
      (offCone i 1 u).mp beforeFirst ((inCone i 1 u).mp ((coneDepth i 1 u on).mpr (by rw [c1]; exact h))))
    have lt : (I i).lo < u.length := by
      rw [c0] at lo
      refine Nat.lt_of_le_of_ne lo (fun h => (noPin i 0 u).mp notStart ?_)
      exact on.trans (by simp [pt,c0,h])
    apply (ret i).2.2 _ lt hi
    have h : R.color u = some (c i) := (painted u).symm.trans eq
    change R.color (pref (I i).ray u.length) = _
    rwa [← on]
  · intro h j
    obtain ⟨on,lo,hi⟩ := (src i u).mp h
    refine ⟨?_,?_⟩
    · intro other
      obtain ⟨on',lo',hi'⟩ := (src j u).mp other
      exact disj i j u.length lo hi lo' hi' (on.symm.trans on')
    · intro other
      have on' := (isOn j u).mp other
      rw [dirOn i u on,dirOn j u on',free i j u.length lo hi (on.symm.trans on')]

end Witness

def witnessTest (A : Aut m) (view : Fin m → Fin l) (lift : Fin l → Fin m)
    (hit : Fin r → Fin m → Prop) : WitnessTest A view lift hit where
  check p := ∃ x : Addr → Fin m × A.Q × (Fin r → Witness.Lane A hit),
    Witness.Cert view lift (fun u => (p u,x u))
  test := Reg.ex (Witness.witnesses A hit) (Witness.certificateReg A view lift hit)
  correct := fun _ painted exactEvents _ =>
    ⟨fun ⟨_,cert⟩ => Witness.certificate_sound painted exactEvents cert,
      Witness.certificate_complete painted exactEvents⟩

end Cost.Prefix
