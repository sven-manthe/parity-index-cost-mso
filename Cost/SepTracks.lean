import Cost.SepRun
import Cost.SepAccept
import Cost.GenericSentence

/-! The two finite alphabets use one set per symbol. The first
block must be guarded, since it is universally quantified. -/
namespace Cost.Sep
open Index Index.Factor Cost.Syntax Cost.Generic

variable (G : Index.Factor.Game)

abbrev count := (dataList G).elems.length
abbrev Vars := Four.Names G.letters (count G) 1 0

def labelBit (a : Data G) : Vars G := .inr (.inl ((dataList G).code a))
def startBit : Vars G := .inr (.inr (.inl 0))

def letter {n : Nat} (i : Fin n) (a : Fin G.letters) : FO (Vars G) n :=
  .member i (.inl a)

def readCell {n : Nat} (i : Fin n) (a : Cell G) : FO (Vars G) n :=
  .conj (letter G i a.1) (.member i (labelBit G a.2))

def domain (X : Aut G.letters) : MSO (Vars G) 0 :=
  .conj (guardF (.fin G.letters) Sum.inl).compile (accepts X (letter G))

def run (q : Fin G.states) : MSO (Vars G) 0 :=
  .conj (guardF (dataList G) (labelBit G)).compile
    (.conj (localF (G := G) q (readCell G)).compile
      (parity (cells G) (tgt (G := G)) (readCell G)))

def bad : MSO (Vars G) 0 :=
  (badF (cells G) (readCell G) (startBit G) (src (G := G)) (tgt (G := G))).compile

def tracks (T : Four.Sets G.letters) (D : Four.Sets (count G)) (U : Four.Sets 1) :
    Addr → Vars G → Bool :=
  fun u => Four.combine (T u) (D u) (U u) Fin.elim0

variable {G}

def InputCode (T : Four.Sets G.letters) (t : Tree G) :=
  ∀ u a, T u a = true ↔ t u = a

def RunCode (D : Four.Sets (count G)) (L : Labeling G) :=
  ∀ u a, D u ((dataList G).code a) = true ↔ pack L u = a

theorem encode (L : Labeling G) : ∃ D, RunCode D L := by
  refine ⟨fun u i => decide (pack L u = (dataList G).read i),fun u a => ?_⟩
  simp

variable (T : Four.Sets G.letters) (D : Four.Sets (count G)) (U : Four.Sets 1)

theorem domain_iff (X : Aut G.letters) :
    (domain G X).eval (Formula.env ∘ tracks G T D U) ↔
      ∃ t : Tree G, InputCode (G := G) T t ∧ X.accepts t := by
  rw [domain,MSO.eval,closedFO_iff,guardF_iff]
  have ok (t : Tree G) (h : InputCode (G := G) T t) :=
    accepts_iff X (letter G) (tracks G T D U) t (fun _ r i a => h (r i) a)
  constructor
  · rintro ⟨⟨t,h⟩,acc⟩
    exact ⟨t,h,(ok t h).mp acc⟩
  · rintro ⟨t,h,acc⟩
    exact ⟨⟨t,h⟩,(ok t h).mpr acc⟩

theorem labelGuard_iff :
    (guardF (dataList G) (labelBit G)).eval (tracks G T D U) Fin.elim0 ↔
      ∃ L : Labeling G, RunCode D L := by
  rw [guardF_iff]
  exact ⟨fun ⟨ρ,h⟩ => ⟨unpack (G := G) ρ,h⟩,fun ⟨L,h⟩ => ⟨pack L,h⟩⟩

variable {T D} {t : Tree G} {L : Labeling G}
  (ht : InputCode (G := G) T t) (hL : RunCode D L)

include ht hL

theorem readCell_iff (n : Nat) (r : Fin n → Addr) (i : Fin n) (x : Cell G) :
    (readCell G i x).eval (tracks G T D U) r ↔ paint t L (r i) = x :=
  (and_congr (ht (r i) x.1) (hL (r i) x.2)).trans (by simp only [paint,Prod.ext_iff])

theorem run_iff (q : Fin G.states) :
    (run G q).eval (Formula.env ∘ tracks G T D U) ↔
      Consistent q t L ∧ ∀ δ, Parity (L.ray δ) := by
  rw [run,MSO.eval,closedFO_iff,labelGuard_iff,and_iff_right ⟨L,hL⟩,MSO.eval,
    closedFO_iff,localF_iff _ _ _ t L (readCell_iff U ht hL),
    parity_iff _ _ _ _ (paint t L) (readCell_iff U ht hL)]
  rfl

theorem bad_iff :
    (bad G).eval (Formula.env ∘ tracks G T D U) ↔
      Bad (fun u => U u 0) (fun u => (G.source (t u) (L.state u) (L.offer u).1).val)
        (fun u => G.lo + (L.offer u).2.val) :=
  (closedFO_iff ..).trans (badF_iff _ _ _ _ (paint t L) (readCell_iff U ht hL) _ _)

end Cost.Sep
