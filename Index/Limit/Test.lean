import Index.Limit.Quiet
import Index.Limit.Task
import Index.Lineage

/-! Effective tests on the set of recurrent moves. -/
namespace Index.Limit
open Round

variable {X : Type} (L : Listing X) (m : X → Bool)

def someHit (f : X → Bool) := L.elems.any (fun x => m x && f x)
def recParity (p : X → Nat) :=
  L.elems.any (fun x => m x && decide (p x % 2 = 0) &&
    L.elems.all (fun y => !m y || decide (p y ≤ p x)))
def recQuiet (o : X → BOp) :=
  someHit L m (fun x => decide (o x = .clear)) ||
  !(someHit L m (fun x => decide (o x = .incrementCheck)))

variable {m} {z : Nat → X}
def Recurs (z : Nat → X) (m : X → Bool) :=
  ∀ x, m x = true ↔ Often (fun i => z i = x)

include L in
theorem recurrent {P : X → Prop} (seen : Recurs z m) :
    Often (fun i => P (z i)) ↔ ∃ x, m x = true ∧ P x := by
  constructor
  · intro h
    obtain ⟨x,_,hp⟩ := Selection.often_finite (xs := L.elems)
      (p := fun x i => z i = x ∧ P x) (by
        intro n
        obtain ⟨i,ge,hi⟩ := h n
        exact ⟨i,ge,_,L.covers _,rfl,hi⟩)
    refine ⟨x,(seen x).mpr ?_,(hp 0).choose_spec.2.2⟩
    intro n
    obtain ⟨i,ge,hi,_⟩ := hp n
    exact ⟨i,ge,hi⟩
  · rintro ⟨x,hx,p⟩ n
    obtain ⟨i,ge,e⟩ := (seen x).mp hx n
    exact ⟨i,ge,by simpa only [e] using p⟩

theorem hit_iff (seen : Recurs z m) (f : X → Bool) :
    someHit L m f = true ↔ Often (fun i => f (z i) = true) := by
  rw [someHit,List.any_eq_true,recurrent L (P := fun x => f x = true) seen]
  simp [L.covers]

theorem recQuiet_iff (seen : Recurs z m) (f : X → BOp) :
    recQuiet L m f = true ↔ Quiet (fun i => f (z i)) := by
  simp only [recQuiet,Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    hit_iff L seen,Ne,decide_eq_true_eq,Quiet]

theorem recParity_iff (seen : Recurs z m) (p : X → Nat) :
    recParity L m p = true ↔ MaxEven (fun i => p (z i)) := by
  simp only [recParity,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨x,_,⟨hx,even⟩,high⟩
    refine ⟨p x,even,(recurrent L (P := fun a => p a = p x) seen).mpr ⟨x,hx,rfl⟩,?_⟩
    have cutoff := not_often (p := fun i => ¬ p (z i) ≤ p x) (by
      rw [recurrent L (P := fun y => ¬p y ≤ p x) seen]
      rintro ⟨y,hy,bad⟩
      exact bad ((high y (L.covers _)).resolve_left (fun f => f hy)))
    simpa [Eventually] using cutoff
  · rintro ⟨e,even,occ,n,bound⟩
    obtain ⟨x,hx,rfl⟩ := (recurrent L (P := fun y => p y = e) seen).mp occ
    refine ⟨x,L.covers _,⟨hx,even⟩,?_⟩
    intro y _
    apply Classical.or_iff_not_imp_left.mpr
    intro hy
    obtain ⟨i,ge,rfl⟩ := (seen y).mp (Classical.byContradiction hy) n
    exact bound i ge

end Index.Limit
