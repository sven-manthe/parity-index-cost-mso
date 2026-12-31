import Cost.Limited

/-! Forgetting tracks commutes with the least regular superset.
The search here is on automata, independently of the syntax-size
argument in LimitedCodeTest for a machine on formula codes. -/
namespace Cost.Prefix
open Index Index.Factor
variable {l m : Nat} (f : Fin m → Fin l)

def imageAut (A : Aut m) : Aut l := projectAut A (fun x y => decide (f y = x))

def image (P : InputTree m → Prop) (t : InputTree l) :=
  ∃ s, f ∘ s = t ∧ P s

theorem image_iff (A : Aut m) (t : InputTree l) :
    (imageAut f A).accepts t ↔ image f A.accepts t := by
  rw [imageAut,projectAut_iff,image]
  simp only [decide_eq_true_eq,funext_iff,Function.comp_def]

theorem least_image {P : InputTree m → Prop} {D : Aut m} (h : LeastRegular P D) :
    LeastRegular (image f P) (imageAut f D) := by
  constructor
  · rintro t ⟨s,rfl,hs⟩
    exact (image_iff ..).mpr ⟨s,rfl,h.1 s hs⟩
  · intro R incl t ht
    let A : Aut m := ⟨R.states,R.initial,R.priority,R.delta ∘ f⟩
    obtain ⟨s,rfl,hs⟩ := (image_iff ..).mp ht
    exact h.2 A (fun s a => incl _ ⟨s,rfl,a⟩) s hs

variable (S : STree m)

def imageSearch (b : Nat) :=
  subsetTest guidableComplement Limit.trees.adapt
    (imageAut f (hull S)) (imageAut f (sublevel S b))

theorem imageSearch_iff (b : Nat) :
    imageSearch f S b = true ↔
      ∀ t, (∃ i, image f (fun s => ¬ S.high s i) t) → image f (fun s => ¬ S.high s b) t := by
  rw [imageSearch,subset_iff]
  have h := least_image f (least_hull S)
  constructor
  · rintro incl t ⟨i,s,rfl,hi⟩
    obtain ⟨u,e,g⟩ := (image_iff ..).mp (incl _ (h.1 _ ⟨s,rfl,i,hi⟩))
    exact ⟨u,e,(sublevel_iff ..).mp g⟩
  · intro incl
    apply h.2
    rintro t ⟨s,rfl,i,hi⟩
    obtain ⟨u,e,g⟩ := incl _ ⟨i,s,rfl,hi⟩
    exact (image_iff ..).mpr ⟨u,e,(sublevel_iff ..).mpr g⟩

theorem image_limited :
    (∃ b, imageSearch f S b = true) ↔ Limited (fun t b => image f (fun s => ¬ S.high s b) t) :=
  exists_congr (imageSearch_iff f S)

end Cost.Prefix
