import Index.Limit.Regular
import Index.Reduction

/-! Common witnesses to failure of separation. The threshold needed
to exclude all small separators is polynomial in their size. -/
namespace Index
namespace Sharp
open Factor

def kappa {Y : Type} (B : BWord Y) (b : Nat) :=
  B.states.elems.length * ((b+1)^B.counters.elems.length * 2)

theorem word_exclusion {Y : Type} [DecidableEq Y] (xs : Listing Y) (B : BWord Y)
    (s : Nat → Y) (b : Nat) (u : Nat → (words.adapt.convert xs B).Out)
    (low : B.low s b) (big : (words.adapt.convert xs B).high s u (kappa B b)) : False := by
  let T := B.tabulate xs
  let M := model T
  have eq : M.bound b = kappa B b := by
    change Sharp.B.bound T b = _
    simp only [Sharp.B.bound,Sharp.B.colors,Listing.prod_len,Listing.arr_len,
      Listing.bool_len,Listing.fin_len]
    rfl
  have high := (M.machine.toWord.preimage_high xs.code s u _).mp big
  rw [← eq] at high
  have cheap : T.machine.low (fun i => xs.code (s i)) b := by
    simpa only [T,BWord.tabulate_low,Listing.read_code] using low
  obtain ⟨v,q,z,p,tr,_,good⟩ := M.machine.decode _ u
  obtain ⟨check,par⟩ := (good _).mp high
  exact M.exclude b _ v q z p tr check par cheap
end Sharp

namespace Factor
open Word Odd
variable (G : Game)

def required (h : Nat) := Sharp.kappa (tester G (0 : Fin (Cost.size G))) h

theorem cap_at (t : Tree G) (R : Pos G → Prop) (h : Nat) (win : Cost.gameCap t R h) :
    Cost.treeCap (translated Sharp.words.adapt G (0 : Fin (Cost.size G))).high
      t R (required G h) := by
  rintro ⟨T,leg,out,score⟩
  obtain ⟨δ,w⟩ := search_iff.mp (Cost.upper win T leg)
  exact Sharp.word_exclusion (letters G (Cost.size G)) (tester G (0 : Fin (Cost.size G)))
    _ h _ ((tester_iff ..).mpr w) (score δ)

theorem misses (p : Fin G.states) (t : Tree G) (h : Nat)
    (large : (rootCost Sharp.words.adapt G p).high t (required G h)) :
    ¬ EveWins t ([],p) h := fun win =>
  (liftTree_high p _ t _).mp large (cap_at G t _ h ⟨_,rfl,win⟩)

theorem EveWins.mono {G : Game} {t : Tree G} {x : Pos G} {h k : Nat}
    (win : EveWins t x h) (le : h ≤ k) : EveWins t x k := by
  obtain ⟨σ,safe,par⟩ := win
  refine ⟨σ,?_,par⟩
  intro w y i r
  exact ⟨(safe w y i r).1.mono le,(safe w y i r).2⟩
end Factor

open Factor
variable {l : Nat}

/-- For each size bound n a single tree defeats every compatible
automaton with at most n states. Its generator size is polynomial in n,
with constants depending on the instance. -/
theorem common_witness (X Y : Aut l) (lo width : Nat) (neg : ¬Separable X Y lo width) :
    ∃ C q s c b : Nat, ∀ n : Nat, ∃ t,
      X.accepts t ∧ Generated t (C * (s * ((q*n+1)^c * 2) + 1)^b) ∧
      ∀ B : Aut l, B.states ≤ n → B.inside lo width →
        (∀ u, B.accepts u → ¬Y.accepts u) → ¬B.accepts t := by
  let D := guidableComplement
  let A := D.build Y
  let G := A.game lo width
  let p := D.start Y
  let S := rootCost Sharp.words.adapt G p
  let W := Word.tester G (0 : Fin (Cost.size G))
  have no : Limit.trees.adapt.test S (guard X) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    exact neg ((D.reduction X Y lo width).mpr
      ((bounded_iff Sharp.words.adapt Limit.trees.adapt G p X).mp yes))
  obtain ⟨C,all⟩ := Limit.regular_witness S X no
  refine ⟨C,A.states,W.states.elems.length,W.counters.elems.length,S.tabulate.counters,?_⟩
  intro n
  obtain ⟨t,xt,big,gen⟩ := all (required G (A.states*n))
  refine ⟨t,xt,gen,?_⟩
  intro B size inside sub hb
  have win := Aut.guide_bound (D.guides Y) (D.initial Y) inside
    (fun u hu => (D.correct Y u).mpr (sub u hu)) t hb
  exact misses G p t _ big (win.mono (Nat.mul_le_mul_left _ size))

end Index
