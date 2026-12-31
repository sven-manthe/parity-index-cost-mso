import Cost.MachineObserve

/-! Any fixed test invariant under the root and the set of realised
forks has a two-name formula. Only the finite profile, and never an
address space, is enumerated in constructing the Boolean combination. -/
namespace Cost.Machine.Shape.Five
open Index Row.Binary Classical

abbrev Fork (α : Type) := α × α × α
abbrev Profile (α : Type) := α × (Fork α → Bool)

variable {α : Type}

def fork (w : Address → α) (u : Address) : Fork α :=
  (w u,w (u ++ [false]),w (u ++ [true]))

open Classical in
noncomputable def profile (w : Address → α) : Profile α :=
  (w [], fun a => decide (∃ u, fork w u = a))

theorem view_profile {w z : Address → α} (eq : profile w = profile z) : View w z := by
  have hits (a) : (∃ u, fork w u = a) ↔ ∃ v, fork z v = a := by
    have := congrFun (congrArg Prod.snd eq) a
    exact (decide_eq_true_iff.symm.trans (iff_of_eq (congrArg (· = true) this))).trans
      decide_eq_true_iff
  have same {u v} (h : fork w u = fork z v) : SameFork w z u v := by
    obtain ⟨here,left,right⟩ := (show w u = z v ∧ w (u ++ [false]) = z (v ++ [false]) ∧
        w (u ++ [true]) = z (v ++ [true]) from by simpa [fork] using h)
    exact ⟨here,fun d => by cases d; exact left; exact right⟩
  refine ⟨congrArg Prod.fst eq,fun u => ?_,fun v => ?_⟩
  · obtain ⟨v,h⟩ := (hits _).mp ⟨u,rfl⟩
    exact ⟨v,same h.symm⟩
  · obtain ⟨u,h⟩ := (hits _).mpr ⟨v,rfl⟩
    exact ⟨u,same h⟩

namespace Observed
variable {f : Env → Address → α} (obs : Observed f)
include obs

theorem forks : Observed fun e u => fork (f e) u :=
  obs.prod ((show Observed fun e u => f e (u ++ [false]) from fun a => (obs a).next false).prod
    (show Observed fun e u => f e (u ++ [true]) from fun a => (obs a).next true))

theorem profiles (ls : Listing α) : Observed fun e _ => profile (f e) := by
  have root : Observed fun e _ => f e [] := fun a => (obs a).atRoot
  apply root.prod
  apply Observed.func (ls.prod (ls.prod ls))
  intro a
  exact ((obs.forks a).somewhere).truth (fun _ _ => decide_eq_true_iff)

theorem invariant (ls : Listing α) (p : (Address → α) → Prop)
    (respect : ∀ {w z}, View w z → (p w ↔ p z)) :
    Definable fun e _ => p (f e) := by
  classical
  let values := ls.prod ((ls.prod (ls.prod ls)).func Listing.bool)
  apply ((obs.profiles ls).test values (fun a => ∃ w, profile w = a ∧ p w)).congr
  intro e u
  constructor
  · rintro ⟨w,eq,yes⟩
    exact (respect (view_profile eq)).mp yes
  · exact fun yes => ⟨_,rfl,yes⟩

end Observed
end Cost.Machine.Shape.Five
