import Cost.DomainCountSpine

/-! Test countability through recurrent subtrees. For a state q at even
priority, mark one path returning to q infinitely often, never exceeding
its priority. In the positive case the language so marked has at most
one *input tree* at each retained q, regardless of ambiguity. -/
namespace Index.Domain
open Factor Round
open Factor.Odd (pref pref_add)
open Cost.Prefix (regular_basis)
open Cost.Prefix.Deactivate (Generator)
variable {l : Nat} (P : Aut l)

namespace Count

theorem buchi_iff (p : Nat → Prop) [DecidablePred p] :
    MaxEven (fun i => if p i then 2 else 1) ↔ Often p := by
  constructor
  · rintro ⟨e,par,often,_⟩ n
    obtain ⟨i,hi,hit⟩ := often n
    refine ⟨i,hi,?_⟩
    dsimp only at hit
    split at hit
    · assumption
    · omega
  · intro h
    refine ⟨2,rfl,?_,0,fun i _ => ?_⟩
    · intro n
      obtain ⟨i,hi,a⟩ := h n
      exact ⟨i,hi,by simp [a]⟩
    · dsimp only; split <;> omega

namespace Recur
variable (q : P.Q)

def machine : Spine l P.Q where
  states := .fin _
  init x := decide (x = q)
  priority x := if x = q then 2 else 1
  side := P
  act x a d y z := decide (P.priority x ≤ P.priority q) &&
    P.delta a x (if d then z else y) (if d then y else z)

def root := (machine P q).table.code (.inl q)

def accepts (t : InputTree l) :=
  ∃ (f : Nat → Layer l) (p : Nat → P.Q), roll f = t ∧ p 0 = q ∧
    (∀ i, Step P (p i) (f i) (p (i+1))) ∧ (∀ i, P.priority (p i) ≤ P.priority q) ∧
    Often (fun i => p i = q)

theorem accepts_iff (t : InputTree l) :
    (fromState (machine P q).aut (root P q)).accepts t ↔ accepts P q t := by
  rw [root,Spine.from_iff _ _ t (by simp [machine]),Spine.accepts_iff]
  constructor
  · rintro ⟨f,e,p,init,step,par⟩
    refine ⟨f,p,e,of_decide_eq_true init,?_,?_,(buchi_iff (fun i => p i = q)).mp par⟩
    · intro i
      obtain ⟨z,k,h⟩ := step i
      exact ⟨z,(Bool.and_eq_true_iff.mp k).2,h⟩
    · intro i
      obtain ⟨z,k,_⟩ := step i
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp k).1
  · rintro ⟨f,p,e,init,step,bound,often⟩
    refine ⟨f,e,p,decide_eq_true init,?_,(buchi_iff (fun i => p i = q)).mpr often⟩
    intro i
    obtain ⟨z,k,h⟩ := step i
    exact ⟨z,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (bound i),k⟩,h⟩

def one :=
  if h : productive (machine P q).aut (root P q) = true then
    Cut.single (witness _ _ h)
  else Cut.noneStock l

theorem leaf (single : varies (machine P q).aut (root P q) = false)
    {t : InputTree l} (ok : accepts P q t) : (one P q).aut.accepts t := by
  have a := (accepts_iff P q t).mpr ok
  have h := (productive_iff ..).mpr ⟨_,a⟩
  rw [one,dite_eq_left h]
  exact (Generator.singleton _ _).mpr ((singleton_iff _ _ h single t).mp a)

theorem two (many : varies (machine P q).aut (root P q) = true) :
    ∃ t s, accepts P q t ∧ accepts P q s ∧ (∃ n, Generated t n) ∧ (∃ n, Generated s n) ∧ t ≠ s := by
  let M := (machine P q).aut
  let x := root P q
  obtain ⟨t,s,a,b,ne⟩ := (varies_iff ..).mp many
  have h : productive M x := (productive_iff ..).mpr ⟨_,a⟩
  let G := witness M x h
  let A := meet (fromState M x) (guidableComplement.build G.aut)
  have spec (u) : A.accepts u ↔ (fromState M x).accepts u ∧ u ≠ G.tree := by
    unfold A
    rw [meet_iff,guidableComplement.correct,G.singleton]
  have ex : ∃ u, A.accepts u := by
    by_cases e : t = G.tree
    · exact ⟨s,(spec s).mpr ⟨b,fun eq => ne (e.trans eq.symm)⟩⟩
    · exact ⟨t,(spec t).mpr ⟨a,e⟩⟩
  obtain ⟨u,n,k,g⟩ := regular_basis A ex
  have ⟨ok,diff⟩ := (spec u).mp k
  exact ⟨u,G.tree,(accepts_iff ..).mp ok,(accepts_iff ..).mp (witness_accepts _ _ h),
    ⟨n,g⟩,witness_generated _ _ h,diff⟩

def bank := Cut.collect ((List.finRange P.states).map (one P))

end Recur
end Count
open Count

def countableTest : Bool :=
  !(List.finRange P.states).any fun q => retained P q && decide (P.priority q % 2 = 0) &&
    varies (Recur.machine P q).aut (Recur.root P q)

theorem countableTest_no : countableTest P = false ↔
    ∃ q, retained P q ∧ P.priority q % 2 = 0 ∧
      varies (Recur.machine P q).aut (Recur.root P q) := by
  simp [countableTest,List.mem_finRange,and_assoc]

theorem cut_of_test (yes : countableTest P) (t : InputTree l) (a : P.accepts t) :
    Cut.Closure (Recur.bank P).aut t := by
  obtain ⟨ρ,ok⟩ := a
  apply Cut.closure_of_ray
  intro d
  let p (i) := ρ (pref d i)
  obtain ⟨e,par,recurs,N,bound⟩ := ok.2 d
  obtain ⟨q,_,often⟩ := Selection.often_finite (xs := List.finRange P.states)
    (p := fun q i => p i = q ∧ P.priority q = e) (by
      intro n
      obtain ⟨i,hi,k⟩ := recurs n
      exact ⟨i,hi,_,List.mem_finRange _,rfl,k⟩)
  obtain ⟨i,hi,iq,eq⟩ := often N
  have keep : retained P q := iq ▸ (show retained P (p i) from kept_run P ok _)
  have single : varies (Recur.machine P q).aut (Recur.root P q) = false := by
    apply Bool.eq_false_iff.mpr
    intro many
    have := (countableTest_no P).mpr ⟨q,keep,eq ▸ par,many⟩
    rw [yes] at this; cases this
  refine ⟨i,Cut.collect_mem (List.mem_map.mpr ⟨q,List.mem_finRange _,rfl⟩)
    (Recur.leaf P q single ?_)⟩
  refine ⟨drop (frames t d) i,drop p i,?_,iq,fun j => step_along P ok d (i+j),?_,?_⟩
  · rw [frames_drop,roll_frames]
  · intro j
    rw [eq]
    exact bound (i+j) (by omega)
  · intro n
    obtain ⟨j,hj,k,_⟩ := often (i+n)
    exact ⟨j-i,by omega,by simpa [Count.drop,show i+(j-i)=j by omega] using k⟩

theorem countable_of_test (yes : countableTest P) : CountableLanguage P :=
  Cut.countable _ _ (Recur.bank P).finite (cut_of_test P yes)

theorem cobuchi_of_test (yes : countableTest P) : Every P 0 1 :=
  Cut.every _ _ (cut_of_test P yes)

end Index.Domain
