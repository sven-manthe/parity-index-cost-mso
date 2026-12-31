import Cost.LimitedCodeFamily
import Cost.LimitedCodeTest

/-! Completeness for limitedness of the open EAE and EAEA orders.
The reduction uses one free set, four quantified sets and one size test. -/
namespace Cost.Computation
open Pilot Pilot.Finite Syntax Machine Machine.Shape.Five

theorem inner_order (F : FO) : Blocks.InOrder [true,false,true] (Parse.inner F) :=
  ⟨1,_,rfl,1,_,rfl,2,_,rfl,rfl⟩

theorem sat_inner (F : FO) (b : Nat) (t : Track 1) :
    sat (Parse.inner F) b t ↔ External.Value F (fun u => t u 0) b := by
  have eq : env t = (fun u => Parse.first (t u 0)) := by
    funext u i
    cases i with
    | inl v => exact nomatch v
    | inr i =>
      have : i = 0 := by omega
      subst i
      rfl
  rw [sat,eq,Parse.inner_iff]

theorem limited_inner (F : FO) (fin : ∀ T, ∃ b, External.Value F T b) :
    Limited (Parse.inner F) ↔ BoundedMatrix F := by
  apply exists_congr
  intro b
  constructor
  · intro test T
    let t : Track 1 := fun u _ => T u
    obtain ⟨c,h⟩ := fin T
    exact (sat_inner F b t).mp (test t ⟨c,(sat_inner ..).mpr h⟩)
  · exact fun h t _ => (sat_inner ..).mpr (h _)

theorem inner_parse_build {X : Type 1} {e : X → Store} {n : Nat}
    {z : X → Nat} (h : Builds e n z) :
    Builds e n (fun i => openCode (Parse.inner (Parse.parse (z i)))) := by
  apply ((constant 1).pair (hard_parse_build h).tail).congr
  intro i
  rw [openCode,code,Embed.hard,word,pack,tail,select_pair]
  rfl

/-- All instances produced by these many-one reductions have finite
values on every assignment, even on invalid safety encodings. -/
theorem limited_hard {l : List Bool} (sub : [true,false,true].Sublist l)
    (R : Problem) (g : SigmaOne R) :
    ∃ F : Nat → FO, Computable (fun i => openCode (Parse.inner (F i))) ∧
      (∀ i, Closed (F i) ∧ Blocks.InOrder l (Parse.inner (F i)) ∧
        ∀ t, ∃ b, sat (Parse.inner (F i)) b t) ∧
      ∀ i, limitedFragment l (openCode (Parse.inner (F i))) ↔ R i := by
  obtain ⟨Φ,C,B,cl,fin,eq⟩ := finite_generator
  obtain ⟨Q,dec,h⟩ := g
  obtain ⟨a,test⟩ := Sim.tag dec
  have id : Computation.Unary (fun x => x) := proj (i := 0) (by decide)
  have ex := expand_build Φ C B ((constant a).pair id)
  have b := translate_unary (g := fun z => openCode (Parse.inner (Parse.parse z))) ex
    (fun h => inner_parse_build h)
  simp only [Parse.roundtrip] at b
  let F (i : Nat) := expand Φ C B (pair a i)
  have order (i) := Blocks.include_order sub _ (inner_order (F i))
  refine ⟨F,b.machine,fun i => ⟨cl _,order i,fun t => ?_⟩,fun i => ?_⟩
  · obtain ⟨c,ok⟩ := fin (pair a i) (fun u => t u 0)
    exact ⟨c,(sat_inner ..).mpr ok⟩
  · rw [limitedFragment_code l (order i),limited_inner _ (fin _)]
    change Family Φ C B (pair a i) ↔ _
    rw [eq]
    exact (test i 0).trans (h i).symm

theorem limitedFragment_complete {l : List Bool} (low : [true,false,true].Sublist l)
    (high : l.Sublist positiveOrder) :
    Complete SigmaOne (limitedFragment l) := by
  refine ⟨limitedFragment_sigma high,fun R g => ?_⟩
  obtain ⟨F,build,_,eq⟩ := limited_hard low R g
  exact ⟨_,build,eq⟩

theorem limited_three : Complete SigmaOne (limitedFragment [true,false,true]) :=
  limitedFragment_complete (List.Sublist.refl _)
    (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))

theorem limited_four : Complete SigmaOne (limitedFragment positiveOrder) :=
  limitedFragment_complete
    (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _)))) (List.Sublist.refl _)

end Cost.Computation
