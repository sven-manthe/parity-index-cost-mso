import Cost.DomainPreimageFrame

/-! States remember whether the node is active, the state of the
output automaton, and the incoming segment maximum. Padding descendants
are inactive and use an even color in the target interval. -/
namespace Index.Domain.Encoding
open Factor Lower
variable {k l : Nat} (M : Map k l) (A : Aut l) (a w : Nat)
namespace Preimage

structure State where
  active : Bool
  q : A.Q
  rank : Fin (w+1)

def states : Listing (State A w) :=
  let L : Listing (Bool × A.Q × Fin (w+1)) := .prod .bool (.prod (.fin _) (.fin _))
  ⟨L.elems.map (fun x => ⟨x.1,x.2.1,x.2.2⟩),
   fun x => List.mem_map.mpr ⟨(x.active,x.q,x.rank),L.covers _,rfl⟩⟩

def pad (a : Nat) := if a % 2 = 0 then a else a+1

def color (q : State A w) := if q.active then a + q.rank.val else pad a

def halt (c : Fin k) : Option (Encoding.Fixed l) :=
  match M.stop with
  | none => none
  | some (z,t) => if c = z then some t else none

theorem out (c : Fin k) (t : Bool → InputTree l) :
    M.out c t = match halt M c with
    | none => (M.frame c).plug t
    | some F => F.tree := by
  unfold halt Map.out
  cases M.stop
  · rfl
  · simp only; split <;> rfl

theorem stop_iff (c : Fin k) (F : Encoding.Fixed l) :
    halt M c = some F ↔ M.stop = some (c,F) := by
  unfold halt
  cases M.stop
  · simp
  · rename_i p; rcases p with ⟨z,t⟩; by_cases h : c = z <;> simp [h,Ne.symm,eq_comm]

def beginAt (x : State A w) : Bool :=
  x.active && (List.finRange A.states).any fun q =>
    A.initial q && (table A M.access q).any fun v => decide (v.1 = x.q)

def check (c : Fin k) (x : State A w) (r : Bool → State A w) : Bool :=
  match halt M c with
  | some F => !(r false).active && !(r true).active && (!x.active || fixedTest A x.q F)
  | none => x.active && (r false).active && (r true).active &&
      branch A (M.frame c) x.q (fun d => (r d).q) (fun d => color A a w (r d))

def Start (x : State A w) :=
  x.active ∧ ∃ q, A.initial q ∧ ∃ n, (x.q,n) ∈ table A M.access q

def Step (c : Fin k) (x : State A w) (r : Bool → State A w) : Prop :=
  match halt M c with
  | some F => (∀ d, (r d).active = false) ∧ (x.active → fixedTest A x.q F)
  | none => x.active ∧ (∀ d, (r d).active) ∧
      branch A (M.frame c) x.q (fun d => (r d).q) (fun d => color A a w (r d))

theorem begin_iff (x : State A w) : beginAt M A w x ↔ Start M A w x := by
  simp only [beginAt,Start,Bool.and_eq_true,List.any_eq_true,List.mem_finRange,true_and,
    decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply exists_congr
  intro q
  exact and_congr_right fun _ =>
    ⟨fun ⟨⟨_,m⟩,h,e⟩ => ⟨m,by dsimp only at e; rwa [← e]⟩,fun ⟨m,h⟩ => ⟨(_,m),h,rfl⟩⟩

theorem check_iff (c : Fin k) (x : State A w) (r : Bool → State A w) :
    check M A a w c x r ↔ Step M A a w c x r := by
  unfold check Step
  cases halt M c <;> cases x.active <;> simp [Bool.forall_bool,and_assoc]

structure Run (s : InputTree k) (r : Addr → State A w) : Prop where
  start : Start M A w (r [])
  step : ∀ u, Step M A a w (s u) (r u) (fun d => r (u++[d]))
  fair : ∀ d : Word.Ray, MaxEven (fun i => color A a w (r (Odd.pref d i)))

def choose (x y : State A w) (d : Bool) := if d then y else x

end Preimage
open Preimage

def preimage : Aut k where
  states := (states A w).elems.length
  initial i := beginAt M A w ((states A w).read i)
  priority i := color A a w ((states A w).read i)
  delta c i j h := check M A a w c ((states A w).read i)
    (choose A w ((states A w).read j) ((states A w).read h))

namespace Preimage

theorem inside (even : ∃ e, a ≤ e ∧ e ≤ a+w ∧ e%2=0) :
    (preimage M A a w).inside a w := by
  obtain ⟨e,lo,hi,par⟩ := even
  intro i
  simp only [preimage,color,pad]
  split <;> first | omega | split <;> omega

theorem runs (s : InputTree k) :
    (preimage M A a w).accepts s ↔ ∃ r, Run M A a w s r := by
  have pick (r : Addr → State A w) (u : Addr) :
      choose A w (r (u++[false])) (r (u++[true])) = fun d => r (u++[d]) := by
    funext d; cases d <;> rfl
  constructor
  · rintro ⟨p,⟨init,step⟩,fair⟩
    let r u := (states A w).read (p u)
    refine ⟨r,(begin_iff ..).mp init,fun u => (check_iff ..).mp ?_,fair⟩
    rw [← pick r u]
    exact step u
  · rintro ⟨r,start,step,fair⟩
    obtain ⟨p,read⟩ := Classical.axiomOfChoice (fun u => (states A w).onto (r u))
    refine ⟨p,⟨?_,?_⟩,?_⟩
    · simp only [preimage,read,begin_iff]; exact start
    · intro u; simp only [preimage,read,pick,check_iff]; exact step _
    · simp only [preimage,read]; exact fair

theorem Run.padded {s r} (h : Run M A a w s r) : M.Padded s := by
  intro z F stop u d eq
  have start := h.step u
  rw [Step,eq,(stop_iff M z F).mpr stop] at start
  have next := h.step (u++[d])
  unfold Step at next
  cases e : halt M (s (u++[d])) with
  | none =>
    rw [e] at next
    exact (Bool.eq_false_iff.mp (start.1 d) next.1).elim
  | some T =>
    have same := (stop_iff M _ T).mp e
    rw [stop] at same
    exact (Prod.mk.inj (Option.some.inj same)).1.symm

end Preimage
end Index.Domain.Encoding
