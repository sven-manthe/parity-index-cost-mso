import Cost.DomainCountImage
/-! Extract two returning segments. Concatenating them in the two
orders gives equal lengths without changing the distinguishing label. -/
namespace Index.Domain.Count
open Factor Round
variable {l : Nat} {α : Type}

theorem roll_short {f g : Nat → Frame α} (u : Addr)
    (eq : ∀ i, i ≤ u.length → f i = g i) : roll f u = roll g u := by
  induction u generalizing f g with
  | nil => rw [roll,roll,eq 0 (Nat.zero_le _)]
  | cons d u ih =>
    rw [roll,roll,eq 0 (Nat.zero_le _)]
    split
    · exact ih (fun i hi => eq (1+i) (by simp; omega))
    · rfl

theorem roll_cancel {f g : Nat → Frame α} {n : Nat}
    (eq : roll f = roll g) (same : ∀ i, i < n → f i = g i) :
    roll (drop f n) = roll (drop g n) := by
  have path : Odd.pref (dirs f) n = Odd.pref (dirs g) n :=
    List.map_congr_left fun i h => congrArg Frame.dir (same i (List.mem_range.mp h))
  rw [← roll_pref,← roll_pref,eq,path]

theorem generated_below {t : InputTree l} {n : Nat} (g : Generated t n) (u : Addr) :
    Generated (below t u) n := by
  obtain ⟨r,d,a,h⟩ := g
  exact ⟨u.foldl d r,d,a,fun v => by simpa [below] using h (u++v)⟩

variable (P : Aut l) (q : P.Q)

structure Loop where
  len : Nat
  pos : 0 < len
  f : Nat → Layer l
  p : Nat → P.Q
  first : p 0 = q
  last : p len = q
  leg : ∀ i, i < len → Step P (p i) (f i) (p (i+1))
  bound : ∀ i, i < len → P.priority (p i) ≤ P.priority q
  regular : ∀ i, i < len → ∃ n, Generated (f i).side n

namespace Loop
variable {P q}

theorem extract {t : InputTree l} (a : Recur.accepts P q t) (gen : ∃ n, Generated t n)
    (k : Nat) : ∃ s : Loop P q, k < s.len ∧ roll s.f = t := by
  obtain ⟨f,p,rfl,init,step,le,often⟩ := a
  obtain ⟨n,g⟩ := gen
  obtain ⟨m,hm,last⟩ := often (k+1)
  have sides (i) : ∃ n, Generated (f i).side n := by
    refine ⟨n,?_⟩
    rw [← roll_side]
    exact generated_below g _
  exact ⟨⟨m,by omega,f,p,init,last,fun i _ => step i,fun i _ => le i,fun i _ => sides i⟩,hm,rfl⟩

def append (s r : Loop P q) : Loop P q where
  len := s.len + r.len
  pos := Nat.add_pos_left s.pos _
  f i := if i < s.len then s.f i else r.f (i-s.len)
  p i := if i < s.len then s.p i else r.p (i-s.len)
  first := by simp [s.pos,s.first]
  last := by simp [r.last]; omega
  leg i lt := by
    by_cases h : i < s.len
    · by_cases j : i+1 < s.len
      · simpa only [ite_eq_left h,ite_eq_left j] using s.leg i h
      · have e : i+1 = s.len := by omega
        have a := s.leg i h
        rw [e,s.last] at a
        simp [h,e,r.first]
        exact a
    · simp only [ite_eq_right h,ite_eq_right (show ¬i+1 < s.len by omega),
        show i+1-s.len = i-s.len+1 by omega]
      exact r.leg _ (by omega)
  bound i lt := by
    split
    · exact s.bound _ (by omega)
    · exact r.bound _ (by omega)
  regular i lt := by
    split
    · exact s.regular _ (by omega)
    · exact r.regular _ (by omega)

theorem distinguish (many : varies (Recur.machine P q).aut (Recur.root P q)) :
    ∃ (s : Bool → Loop P q) (u : Addr), (∀ b, (s b).len = (s false).len) ∧
      (∀ b, u.length < (s b).len) ∧ roll (s false).f u ≠ roll (s true).f u := by
  obtain ⟨t,v,a,b,g,h,ne⟩ := Recur.two P q many
  have diff : ∃ u, t u ≠ v u := Classical.byContradiction fun no =>
    ne (funext fun u => Classical.byContradiction fun eq => no ⟨u,eq⟩)
  obtain ⟨u,diff⟩ := diff
  obtain ⟨s,hs,es⟩ := extract a g u.length
  obtain ⟨r,hr,er⟩ := extract b h u.length
  refine ⟨fun z => if z then r.append s else s.append r,u,?_,?_,?_⟩
  · intro z; cases z <;> simp [append,Nat.add_comm]
  · intro z; cases z <;> simp [append] <;> omega
  · change roll (s.append r).f u ≠ roll (r.append s).f u
    have left := roll_short (f := (s.append r).f) (g := s.f) u
      (fun i hi => by simp [append,show i < s.len by omega])
    have right := roll_short (f := (r.append s).f) (g := r.f) u
      (fun i hi => by simp [append,show i < r.len by omega])
    rw [left,right,es,er]
    exact diff

end Loop


/-- Only the initial segment of the array matters. The default frame
also handles the case of an empty access path. -/
theorem stem (c : Context l) (defaultFrame : Layer l) :
    ∃ (n : Nat) (s : Nat → Layer l),
      (∀ i, i < n → ∃ m, Generated (s i).side m) ∧
      ∀ f, (∀ i, i < n → f i = s i) → roll f = c.fill (roll (drop f n)) := by
  induction c with
  | hole =>
    exact ⟨0,fun _ => defaultFrame,by omega,fun f _ => by rw [drop_zero]; rfl⟩
  | left a c t h ih =>
    obtain ⟨n,s,reg,eq⟩ := ih
    refine ⟨n+1,fun i => Nat.casesOn i (Frame.mk a false t) s,?_,?_⟩
    · rintro (_|i) hi
      · exact h
      · exact reg i (by omega)
    intro f agree
    have first : f 0 = ⟨a,false,t⟩ := agree 0 (by omega)
    have tail := eq (drop f 1) (fun i hi => by
      change f (1+i) = _
      rw [Nat.add_comm]
      exact agree (i+1) (by omega))
    rw [drop_drop,Nat.add_comm 1] at tail
    funext u
    rcases u with _|⟨_|_,v⟩ <;> simp [roll,first,tail,Context.fill,graft]
  | right a t h c ih =>
    obtain ⟨n,s,reg,eq⟩ := ih
    refine ⟨n+1,fun i => Nat.casesOn i (Frame.mk a true t) s,?_,?_⟩
    · rintro (_|i) hi
      · exact h
      · exact reg i (by omega)
    intro f agree
    have first : f 0 = ⟨a,true,t⟩ := agree 0 (by omega)
    have tail := eq (drop f 1) (fun i hi => by
      change f (1+i) = _
      rw [Nat.add_comm]
      exact agree (i+1) (by omega))
    rw [drop_drop,Nat.add_comm 1] at tail
    funext u
    rcases u with _|⟨_|_,v⟩ <;> simp [roll,first,tail,Context.fill,graft]
end Index.Domain.Count
