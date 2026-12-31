import Index.Thresholds
import Index.Separation

/-! A single candidate computed from the two input tables and the target
interval. It succeeds whenever any separator exists. -/
namespace Index.Factor
open Word Odd
variable (G : Game)

def costThreshold (k : Nat) :=
  Sharp.wordThreshold (letters G (Cost.size G)) (tester G (0 : Fin (Cost.size G))) k

theorem cheap_at (t : Tree G) (R : Pos G → Prop) (k : Nat)
    (small : Cost.treeCap (translated Sharp.words.adapt G (0 : Fin (Cost.size G))).high t R k) :
    Cost.tableCap t R (costThreshold G k) := by
  intro T legal
  apply Classical.byContradiction
  intro no
  obtain ⟨σ,resolve⟩ :=
    Sharp.word_bound (letters G (Cost.size G)) (tester G (0 : Fin (Cost.size G))) k
  apply small
  refine ⟨T,legal,fun a d => σ (history t R T a) (symbol t R T a d),?_⟩
  intro δ
  have large := resolve (read t R T (fromRoot δ)) (fun low =>
    no (search_iff.mpr ⟨δ,(tester_iff ..).mp low⟩))
  simp only [history_eq]
  exact large

variable (p : Fin G.states) (X : Aut G.letters)

def gameThreshold :=
  (Optimized.bound G).corr
    (costThreshold G (Limit.treeThreshold (rootCost Sharp.words.adapt G p) X))

theorem wins_at (yes : bounded Sharp.words.adapt Limit.trees.adapt G p X = true)
    (t : Tree G) (hx : X.accepts t) : EveWins t ([],p) (gameThreshold G p X) := by
  let S := rootCost Sharp.words.adapt G p
  let k := Limit.treeThreshold S X
  have no := Limit.tree_bound S X yes t hx
  have cap := cheap_at G t (fun x => x = ([],p)) k
    (Classical.byContradiction (fun h => no ((liftTree_high ..).mpr h)))
  obtain ⟨x,h,win⟩ := Cost.lower cap
  exact h ▸ win

end Index.Factor

namespace Index.Complement
open Factor

variable {l : Nat} (C : Complement) (X Y : Aut l) (lo w : Nat)

def cap := gameThreshold ((C.build Y).game lo w) (C.start Y) X

def direct := C.candidate Y lo w (C.cap X Y lo w)

theorem direct_iff :
    Separates X Y lo w (C.direct X Y lo w) ↔ Separable X Y lo w := by
  refine ⟨fun h => ⟨_,h⟩,fun sep => ?_⟩
  let L : Library := ⟨C,Sharp.words.adapt,Limit.trees.adapt⟩
  have yes := (L.separation_iff X Y lo w).mpr sep
  exact C.candidate_sound X Y lo w _ (fun t hx =>
    (C.candidate_iff ..).mpr (wins_at _ _ _ yes t hx))

def stateCount :=
  let q := (C.build Y).states
  let c := ((C.build Y).game lo w).colors
  let h := C.cap X Y lo w
  q * (q*q) * (w+1) * 2 * 2 * (4*(h+1)+1) ^ (c*(w+1))

theorem direct_size : (C.direct X Y lo w).states = C.stateCount X Y lo w :=
  cap_size _ _ _

end Index.Complement
