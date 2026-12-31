import Cost.PrefixRegular

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l : Nat}

/-- A finite move assignment computes its state at any address. -/
def addressRun {Q : Type} (start : Q) (next : Addr → Q → Bool → Q) (a : Addr) : Q :=
  (a.foldl (fun (uq : Addr × Q) d => (uq.1++[d],next uq.1 uq.2 d)) ([],start)).2

theorem addressRun_root {Q : Type} (start : Q) (next : Addr → Q → Bool → Q) :
    addressRun start next [] = start := rfl

theorem addressRun_child {Q : Type} (start : Q) (next : Addr → Q → Bool → Q) (a : Addr) (d : Bool) :
    addressRun start next (a++[d]) = next a (addressRun start next a) d := by
  have loc (a : Addr) : (a.foldl (fun (uq : Addr × Q) d => (uq.1++[d],next uq.1 uq.2 d)) ([],start)).1 = a := by
    induction a using Labeling.snocInd with
    | nil => rfl
    | snoc a d ih => simp [List.foldl_append,ih]
  simp [addressRun,List.foldl_append,loc]

theorem covers_address (a : Addr) (d : Bool) :
    ∃ δ : Word.Ray, pref δ a.length = a ∧ δ a.length = d := by
  let δ : Word.Ray := fun i => a[i]?.getD d
  refine ⟨δ,?_,by simp [δ]⟩
  apply List.ext_getElem (by simp [pref])
  intro i _ hi
  simp [pref,δ,List.getElem?_eq_getElem hi]

theorem maxEven_succ {f : Nat → Nat} : MaxEven (fun i => f (i+1)) ↔ MaxEven f := by
  constructor
  · rintro ⟨e,even,rec,n,limit⟩
    refine ⟨e,even,?_,n+1,?_⟩
    · intro k
      obtain ⟨i,hi,eq⟩ := rec k
      exact ⟨i+1,by omega,eq⟩
    · intro i hi
      simpa only [show i-1+1 = i by omega] using limit (i-1) (by omega)
  · rintro ⟨e,even,rec,n,limit⟩
    refine ⟨e,even,?_,n,fun i hi => limit (i+1) (by omega)⟩
    intro k
    obtain ⟨i,hi,eq⟩ := rec (k+1)
    exact ⟨i-1,by omega,by simpa only [show i-1+1 = i by omega] using eq⟩

namespace Fixed
variable (T : TreeTable l)

def palette : List Nat :=
  0 :: (((Listing.fin T.states).prod ((Listing.fin l).prod
    ((Listing.fin T.moves).prod Listing.bool))).elems.map
    (fun z => T.priority z.1 z.2.1 z.2.2.1 z.2.2.2))

def top : Nat := (palette T).max (by simp [palette])

theorem priority_le (q : Fin T.states) (a : Fin l) (u : Fin T.moves) (d : Bool) :
    T.priority q a u d ≤ top T := by
  apply List.le_max_of_mem (l := palette T)
  exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(q,a,u,d),Listing.covers _ _,rfl⟩))

def saturation (k : Nat) (op : SOp) (n : Fin (k+2)) : Fin (k+2) :=
  ⟨min (Sharp.advance op n.val) (k+1),Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

abbrev Q (k : Nat) := Fin T.states × (Fin T.counters → Fin (k+2)) × Fin (top T+1)

def highAt (k : Nat) (q : Q T k) (a : Fin l) (u : Fin T.moves) (d : Bool) : Bool :=
  T.legal q.1 a u d &&
    (List.finRange T.counters).all (fun c =>
      !(decide (T.action q.1 a u d c = .checkReset)) || decide ((q.2.1 c).val = k+1))

theorem highAt_iff {k : Nat} {q : Q T k} {a : Fin l} {u : Fin T.moves} {d : Bool} :
    highAt T k q a u d ↔ T.legal q.1 a u d ∧
      ∀ c, T.action q.1 a u d c = .checkReset → (q.2.1 c).val = k+1 := by
  simp only [highAt,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  simp [Classical.or_iff_not_imp_left]

def start (k : Nat) : Q T k := (T.start,fun _ => 0,⟨0,Nat.zero_lt_succ _⟩)

def move (k : Nat) (q : Q T k) (a : Fin l) (u : Fin T.moves) (d : Bool) : Q T k :=
  (T.next q.1 a u d,fun c => saturation k (T.action q.1 a u d c) (q.2.1 c),
    ⟨T.priority q.1 a u d,Nat.lt_succ_of_le (priority_le T q.1 a u d)⟩)

def monitor (k : Nat) : Whole l :=
  letI : DecidableEq (Fin T.counters → Fin (k+2)) := Listing.decFunc (.fin _)
  { Q := Q T k
    U := Fin T.moves
    states := .prod (.fin _) (.prod (.arr _ (.fin _)) (.fin _))
    moves := .fin _
    eq := inferInstance
    eqU := inferInstance
    initial := fun q => decide (q = start T k)
    legal := fun q a u => highAt T k q a u false && highAt T k q a u true
    next := move T k
    priority := fun q => q.2.2.val }

theorem initial_iff {k : Nat} {q : Q T k} : (monitor T k).initial q ↔ q = start T k := by
  simp [monitor]

variable {t : InputTree l} {k : Nat} {u : Addr → Fin T.moves}

private theorem ray_spec {q : Addr → Q T k} (ini : q [] = start T k)
    (step : ∀ a d, q (a++[d]) = move T k (q a) (t a) (u a) d) (δ : Word.Ray) :
    (∀ i, (q (pref δ i)).1 = T.machine.rayState t u δ i) ∧
    (∀ c i, (q (pref δ i)).2.1 c =
      min (sCount (fun j => T.action (q (pref δ j)).1 (t (pref δ j)) (u (pref δ j)) (δ j) c) i) (k+1)) ∧
    (∀ i, (q (pref δ (i+1))).2.2.val =
      T.priority (q (pref δ i)).1 (t (pref δ i)) (u (pref δ i)) (δ i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    induction i with
    | zero => rw [show pref δ 0 = [] from rfl,ini]; rfl
    | succ i ih =>
      rw [Odd.pref_succ,step]
      erw [STree.rayState,← ih]
      rfl
  · intro c i
    induction i with
    | zero => rw [show pref δ 0 = [] from rfl,ini]; rfl
    | succ i ih =>
      rw [Odd.pref_succ,step]
      change min (Sharp.advance (T.action _ _ _ _ _) _) (k+1) = _
      rw [ih]
      simp only [sCount]
      cases T.action (q (pref δ i)).1 (t (pref δ i)) (u (pref δ i)) (δ i) c <;>
        simp only [Sharp.advance] <;> omega
  · intro i
    rw [Odd.pref_succ,step]
    rfl

theorem monitor_iff (t : InputTree l) (k : Nat) :
    (monitor T k).accepts t ↔ T.machine.high t k := by
  letI : DecidableEq (Fin T.counters → Fin (k+2)) := Listing.decFunc (.fin _)
  constructor
  · rintro ⟨q,u,ini,leg,step,parity⟩
    have root : q [] = start T k := (initial_iff T).mp ini
    refine ⟨u,fun δ => ?_⟩
    obtain ⟨state,counter,priority⟩ := ray_spec T root step δ
    have legal (i : Nat) : T.legal (q (pref δ i)).1 (t (pref δ i)) (u (pref δ i)) (δ i) ∧
      ∀ c, T.action (q (pref δ i)).1 (t (pref δ i)) (u (pref δ i)) (δ i) c = .checkReset →
        ((q (pref δ i)).2.1 c).val = k+1 := by
      have h := Bool.and_eq_true_iff.mp (leg (pref δ i))
      cases d : δ i
      · exact (highAt_iff T).mp h.1
      · exact (highAt_iff T).mp h.2
    refine ⟨fun i => by rw [← state i]; exact (legal i).1,?_,?_⟩
    · simp only [← state]
      have h := (maxEven_succ (f := fun i => (q (pref δ i)).2.2.val)).mpr (parity δ)
      simpa only [priority,TreeTable.machine] using h
    · intro c i check
      simp only [TreeTable.machine] at state check ⊢
      simp only [← state] at check ⊢
      have cap := (legal i).2 c check
      have eq := counter c i
      omega
  · rintro ⟨u,high⟩
    let q := addressRun (start T k) (fun a z d => move T k z (t a) (u a) d)
    have edge : ∀ a d, q (a++[d]) = move T k (q a) (t a) (u a) d :=
      addressRun_child _ _
    have root : q [] = start T k := rfl
    refine ⟨q,u,(initial_iff T).mpr root,?_ ,edge,?_⟩
    · intro a
      apply Bool.and_eq_true_iff.mpr
      have pass (d : Bool) : highAt T k (q a) (t a) (u a) d = true := by
        obtain ⟨δ,addr,dir⟩ := covers_address a d
        obtain ⟨state,counters,_⟩ := ray_spec T root edge δ
        have h := high δ
        dsimp only [STree.rayHigh] at h
        simp only [TreeTable.machine] at state h
        simp only [← state] at h
        apply (highAt_iff T).mpr
        refine ⟨by simpa only [addr,dir] using h.1 a.length,?_⟩
        intro c chk
        have eq := counters c a.length
        rw [addr] at eq
        have large := h.2.2 c a.length (by simpa only [addr,dir] using chk)
        omega
      exact ⟨pass false,pass true⟩
    · intro δ
      apply (maxEven_succ (f := fun i => (q (pref δ i)).2.2.val)).mp
      obtain ⟨state,_,priority⟩ := ray_spec T root edge δ
      have h := (high δ).2.1
      simpa only [priority,state,TreeTable.machine] using h

def capAut (k : Nat) : Aut l := (monitor T k).automaton

theorem capAut_iff (t : InputTree l) (k : Nat) : (capAut T k).accepts t ↔ T.machine.high t k :=
  ((monitor T k).automaton_iff t).trans (monitor_iff T t k)

end Fixed
end Cost.Prefix
