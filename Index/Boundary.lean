import Index.Reduction

/-! Boundary cases for the public decision specification. -/
namespace Index
variable {l : Nat} {X Y : Aut l} {lo w : Nat}

def empty (l : Nat) : Aut l where
  states := 0
  initial := Fin.elim0
  priority := Fin.elim0
  delta _ := Fin.elim0

theorem empty_iff (t : InputTree l) : ¬(empty l).accepts t :=
  fun ⟨ρ,_⟩ => Fin.elim0 (ρ [])

theorem odd_singleton (odd : lo % 2 = 1) :
    Separable X Y lo 0 ↔ ∀ t, ¬X.accepts t := by
  constructor
  · rintro ⟨B,range,pos,_⟩ t hx
    obtain ⟨ρ,_,par⟩ := pos t hx
    obtain ⟨e,even,recurs,_⟩ := par (fun _ => false)
    obtain ⟨i,_,atI⟩ := recurs 0
    have := range (ρ (Factor.Odd.pref (fun _ => false) i))
    have he : lo = e := Nat.le_antisymm this.1 this.2 |>.trans atI
    omega
  · intro no
    exact ⟨empty l,fun q => Fin.elim0 q,fun t inX => (no t inX).elim,
      fun t inB => (empty_iff t inB).elim⟩

theorem overlap (t : InputTree l) (hx : X.accepts t) (hy : Y.accepts t) :
    Algorithms.separate X Y lo w = none := by
  apply (Algorithms.no_separator X Y lo w).mpr
  exact fun ⟨_,_,p,n⟩ => n t (p t hx) hy

theorem even_singleton (even : lo % 2 = 0) (no : ∀ t, ¬Y.accepts t) :
    Separable X Y lo 0 := by
  let all : Aut l := ⟨1,fun _ => true,fun _ => lo,fun _ _ _ _ => true⟩
  refine ⟨all,fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩,fun t _ => ?_,fun t _ => no t⟩
  exact ⟨fun _ => ⟨0,Nat.zero_lt_one⟩,⟨rfl,fun _ => rfl⟩,fun _ =>
    ⟨lo,even,fun n => ⟨n,Nat.le_refl _,rfl⟩,0,fun _ _ => Nat.le_refl _⟩⟩

end Index
