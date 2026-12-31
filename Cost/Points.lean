import Cost.Reg

/-! Quantification over individual addresses using singleton tracks. -/
namespace Cost.Reg
open Index Index.Factor
variable {L : Type}

def pin (u : Addr) (v : Addr) := decide (v = u)
@[simp] theorem pin_iff {u v : Addr} : pin u v = true ↔ v = u := by simp [pin]

def one (bit : L → Bool) : Reg (fun t => ∃ u, (fun v => bit (t v)) = pin u) := by
  let a := somewhere (fun x => bit x = true)
  let b := somewhere (fun x : L × Bool => bit x.1 = true ∧ x.2 = true)
  let c := all (fun x : L × Bool => bit x.1 = true → x.2 = true)
  refine (a.and (allLabels Listing.bool (b.implies c))).congr ?_
  intro t
  constructor
  · rintro ⟨⟨u,h⟩,uniq⟩
    refine ⟨u,funext fun v => Bool.eq_iff_iff.mpr ⟨fun g => uniq (pin u) ⟨u,h,pin_iff.mpr rfl⟩ v g,
      fun g => ?_⟩⟩
    exact (pin_iff.mp g).symm ▸ h
  · rintro ⟨u,eq⟩
    have same (v) : bit (t v) = true ↔ v = u := by rw [congrFun eq v,pin_iff]
    refine ⟨⟨u,(same u).mpr rfl⟩,?_⟩
    rintro x ⟨v,hv,yes⟩ w hw
    change x w = true
    rw [(same w).mp hw,← (same v).mp hv]
    exact yes

def point {P : (Addr → L × Bool) → Prop} (r : Reg P) :
    Reg (fun t : Addr → L => ∃ u, P (fun v => (t v,pin u v))) := by
  refine (ex Listing.bool ((one (Prod.snd (α := L))).and r)).congr ?_
  intro t
  constructor
  · rintro ⟨x,⟨u,h⟩,ok⟩
    change x = pin u at h
    exact ⟨u,h ▸ ok⟩
  · rintro ⟨u,h⟩
    exact ⟨pin u,⟨u,rfl⟩,h⟩

def eachPoint {P : (Addr → L × Bool) → Prop} (r : Reg P) :
    Reg (fun t : Addr → L => ∀ u, P (fun v => (t v,pin u v))) :=
  (point r.neg).neg.congr fun t => by simp

theorem side_child (u v : Addr) (b d : Bool) :
    u ++ [b] <+: v ++ [d] ↔ u ++ [b] <+: v ∨ (u = v ∧ b = d) := by
  constructor
  · intro h
    by_cases le : (u++[b]).length ≤ v.length
    · left
      rw [List.prefix_iff_eq_take] at *
      rwa [List.take_append_of_le_length le] at h
    have eq := h.eq_of_length (by have := h.length_le; simp at *; omega)
    have s := List.append_inj eq (by have := congrArg List.length eq; simp_all)
    exact .inr ⟨s.1,by simpa using s.2⟩
  · rintro (h|⟨rfl,rfl⟩)
    · exact h.trans (List.prefix_append ..)
    · exact List.prefix_refl _

def Subtree (d : Bool) (x y : Addr → Bool) :=
  y [] = false ∧ ∀ u e, y (u++[e]) = true ↔ y u = true ∨ (x u = true ∧ d = e)

def subtree (d : Bool) (x y : L → Bool) :
    Reg (fun t => Subtree d (fun u => x (t u)) (fun u => y (t u))) :=
  (top (fun a => y a = false)).and (edge (fun a e b => y b = true ↔ y a = true ∨ (x a = true ∧ d = e)))

theorem subtree_iff (d : Bool) (u : Addr) (y : Addr → Bool) :
    Subtree d (pin u) y ↔ ∀ v, y v = true ↔ u++[d] <+: v := by
  constructor
  · intro h v
    induction v using Labeling.snocInd with
    | nil => simp [h.1]
    | snoc v b ih => rw [h.2,side_child,ih,pin_iff,eq_comm (a := v)]
  · intro h
    exact ⟨Bool.eq_false_iff.mpr (by simp [h]),fun v e => by rw [h,side_child,h,pin_iff,eq_comm (a := v)]⟩

end Cost.Reg
