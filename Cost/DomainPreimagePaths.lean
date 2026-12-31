import Cost.GuardPath
import Cost.DomainPreimageMachine

/-! Segment maxima are recorded on entry to the next context.
Context depths and branch directions may depend on the input. -/
namespace Index.Domain.Encoding.Preimage
open Factor Lower
open Factor.Odd (pref pref_succ)
open Cost.Prefix (addressRun addressRun_child maxEven_succ)
variable {k l : Nat} (M : Map k l) (s : InputTree k)

def route : Addr → Addr := addressRun (way M.access)
  (fun u v d => v ++ path (M.frame (s u)) d)

theorem route_child (u : Addr) (d : Bool) : route M s (u++[d]) =
    route M s u ++ path (M.frame (s u)) d :=
  addressRun_child ..

theorem ray (d : Word.Ray) : ∃ δ, ∀ i, Visits δ (route M s (pref d i)) := by
  apply Cost.Projection.Guard.nested
  intro i
  rw [pref_succ,route_child]
  generalize eq : M.frame (s (pref d i)) = F
  have pos := path_pos F (d i)
  cases hx : path F (d i) with
  | nil => contradiction
  | cons b v => exact ⟨b,v,rfl⟩

theorem records {A : Aut l} (p : Piece A) (d δ : Word.Ray) (v : Nat → Nat)
    (visits : ∀ i, Visits δ (route M s (pref d i)))
    (high : ∀ i, let u := pref d i
      sweep (pr A (below p (route M s u))) (path (M.frame (s u)) (d i)) = v (i+1)) :
    MaxEven (fun i => pr A p (pref δ i)) ↔ MaxEven v := by
  let st : Stretch := {
    cut := fun i => (route M s (pref d i)).length
    step := fun i => by
      rw [pref_succ,route_child,List.length_append]
      exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (path_pos _ _))
  }
  have recs : st.Records (fun i => pr A p (pref δ i)) (fun i => v (i+1)) := by
    intro i
    have peak := sweep_peak (pr A (below p (route M s (pref d i))))
      (path (M.frame (s (pref d i))) (d i)) (path_pos _ _)
    rw [show sweep _ _ = _ from high i] at peak
    have peak' : OnPath (pr A p) (route M s (pref d i))
        (path (M.frame (s (pref d i))) (d i)) (v (i+1)) := peak
    exact peak'.segment (visits i) ((visits (i+1)).trans (by rw [pref_succ,route_child]))
  exact recs.fair.trans maxEven_succ

end Index.Domain.Encoding.Preimage
