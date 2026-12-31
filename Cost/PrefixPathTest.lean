import Cost.PrefixFixed
import Cost.PrefixPublic

namespace Cost.Prefix
open Index Index.Factor
open Index.Factor.Odd (pref)

variable {l : Nat}

/-- A nondeterministic path test. A chosen direction and successor
state are part of one move. All unchosen subtrees go to an even sink. -/
structure PathTest (l : Nat) where
  Q : Type
  states : Listing Q
  eq : DecidableEq Q
  initial : Q → Bool
  edge : Fin l → Q → Bool → Q → Bool
  priority : Q → Nat

namespace PathTest
variable (F : PathTest l)

def passes (t : InputTree l) :=
  ∃ (δ : Word.Ray) (q : Nat → F.Q), F.initial (q 0) ∧
    (∀ i, F.edge (t (pref δ i)) (q i) (δ i) (q (i+1))) ∧ MaxEven (fun i => F.priority (q i))

abbrev whole : Whole l :=
  letI := F.eq
  { Q := Option F.Q
    U := Option (Bool × F.Q)
    states := F.states.option
    moves := (Listing.bool.prod F.states).option
    eq := inferInstance
    eqU := inferInstance
    initial := fun q => (q.map F.initial).getD false
    legal := fun q a u =>
      match q,u with
      | none,none => true
      | some q,some (d,v) => F.edge a q d v
      | _,_ => false
    next := fun _ _ u d => u.bind (fun (e,q) => if d=e then some q else none)
    priority := fun q => (q.map F.priority).getD 0 }

def automaton : Aut l := F.whole.automaton

theorem whole_iff (t : InputTree l) : F.whole.accepts t ↔ F.passes t := by
  constructor
  · rintro ⟨q,u,ini,legal,step,fair⟩
    let a : Nat → Addr := Nat.rec [] (fun _ x => x++[(u x).map Prod.fst |>.getD false])
    let δ i := ((u (a i)).map Prod.fst).getD false
    have addr (i) : pref δ i = a i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Odd.pref_succ,ih]
    have someQ (i) : ∃ v, q (a i) = some v := by
      induction i with
      | zero =>
        cases h : q [] with
        | none =>
          change ((q []).map F.initial).getD false = true at ini
          simp [h] at ini
        | some v => exact ⟨v,rfl⟩
      | succ i ih =>
        obtain ⟨v,hv⟩ := ih
        have l := legal (a i)
        change (match q (a i),u (a i) with
          | none,none => true
          | some q,some (d,v) => F.edge (t (a i)) q d v
          | _,_ => false) = true at l
        rw [hv] at l
        cases e : u (a i) with
        | none => simp [e] at l
        | some next =>
          obtain ⟨d,w⟩ := next
          have st := step (a i) d
          change q (a i++[d]) = (u (a i)).bind (fun (e,q) => if d=e then some q else none) at st
          have aq : a (i+1) = a i++[d] := by simp [a,e]
          exact ⟨w,by simpa [aq,e] using st⟩
    obtain ⟨v,atV⟩ := Classical.axiomOfChoice someQ
    refine ⟨δ,v,?_,?_,?_⟩
    · change ((q (a 0)).map F.initial).getD false = true at ini
      simpa only [atV,Option.map_some,Option.getD_some] using ini
    · intro i
      have l := legal (a i)
      have st := step (a i) (δ i)
      change q (a i++[δ i]) = (u (a i)).bind (fun (e,q) => if δ i=e then some q else none) at st
      change q (a (i+1)) = _ at st
      erw [atV (i+1)] at st
      change (match q (a i),u (a i) with
        | none,none => true
        | some q,some (d,v) => F.edge (t (a i)) q d v
        | _,_ => false) = true at l
      rw [atV] at l
      cases h : u (a i) with
      | none => simp [h] at l
      | some z =>
        obtain ⟨d,w⟩ := z
        have dir : δ i = d := by simp [δ,h]
        have eq : v (i+1) = w := by simpa [h,dir] using st
        simpa [addr,dir,eq,h] using l
    · have h := fair δ
      change MaxEven (fun i => ((q (pref δ i)).map F.priority).getD 0) at h
      simpa only [addr,atV,Option.map_some,Option.getD_some] using h
  · rintro ⟨δ,q,init,trans,parity⟩
    let live (a : Addr) := a = pref δ a.length
    have dec (a : Addr) : Decidable (live a) := inferInstanceAs (Decidable (a = pref δ a.length))
    let state (a : Addr) := if live a then some (q a.length) else none
    let move (a : Addr) := if live a then some (δ a.length,q (a.length+1)) else none
    have live_next (a : Addr) (d : Bool) : live (a++[d]) ↔ live a ∧ d = δ a.length := by
      change a++[d] = pref δ (a++[d]).length ↔ _
      rw [show (a++[d]).length = a.length+1 by simp,Odd.pref_succ]
      constructor
      · intro same
        have h := List.append_inj same (by simp)
        exact ⟨h.1,by simpa using h.2⟩
      · rintro ⟨h,e⟩
        change a = pref δ a.length at h
        rw [e]
        exact congrArg (fun u => u++[δ a.length]) h
    refine ⟨state,move,?_ ,?_ ,?_ ,?_⟩
    · change ((state []).map F.initial).getD false = true
      have h : live [] := rfl
      simpa [state,h] using init
    · intro a
      by_cases h : live a
      · have step := trans a.length
        change a = pref δ a.length at h
        rw [← h] at step
        simpa [state,move,show live a from h] using step
      · simp [state,move,h]
    · intro a d
      change state (a++[d]) = (move a).bind (fun (e,q) => if d=e then some q else none)
      by_cases h : live a
      · by_cases eq : d = δ a.length
        · have next := (live_next a (δ a.length)).mpr ⟨h,rfl⟩
          simp [state,move,h,next,eq]
        · have next : ¬ live (a++[d]) := fun z => eq ((live_next a d).mp z).2
          simp [state,move,h,next,eq]
      · have next : ¬ live (a++[d]) := fun z => h ((live_next a d).mp z).1
        simp [state,move,h,next]
    · intro η
      by_cases eq : η=δ
      · subst η
        have hit (i) : live (pref δ i) := by simp [live]
        simpa [whole,state,hit] using parity
      · have ex : ∃ i, pref η i ≠ pref δ i := by
          apply Classical.byContradiction
          intro no
          exact eq (funext fun i => ray_agree_down (δ := η) (η := δ)
            (Classical.byContradiction (fun h => no ⟨i+1,h⟩)) (Nat.lt_succ_self _))
        obtain ⟨n,diff⟩ := ex
        have none (i) (ni : n ≤ i) : ¬ live (pref η i) := by
          intro h
          have same : pref η i = pref δ i := by simpa [live] using h
          exact diff (pref_agree_down same ni)
        exact ⟨0,rfl,fun k => ⟨max k n,by omega,by simp [state,none _ (Nat.le_max_right _ _)]⟩,
          n,fun i hi => by simp [state,none i hi]⟩

theorem automaton_iff (t : InputTree l) : F.automaton.accepts t ↔ F.passes t :=
  (F.whole.automaton_iff t).trans (whole_iff F t)

end PathTest
end Cost.Prefix
