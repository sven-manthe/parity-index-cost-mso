import Cost.SepBad
import Cost.SepParity

/-! Local consistency of whole moves. Keep both reply identities so the
same formula works for every binary factor game. -/
namespace Cost.Sep
open Index Index.Factor Cost.Syntax Cost.Generic

variable (G : Index.Factor.Game)

abbrev Data := Fin G.states × Offer G × Reply G × Reply G
abbrev Cell := Fin G.letters × Data G

def dataList : Listing (Data G) :=
  (.prod (.fin _) (.prod (.prod (.fin _) (.fin _)) (.prod (.fin _) (.fin _))))

def cells : Listing (Cell G) := .prod (.fin _) (dataList G)

variable {G}

def pack (L : Labeling G) (u : Addr) : Data G :=
  (L.state u,L.offer u,L.reply u false,L.reply u true)

def answer (a : Data G) (d : Bool) : Reply G :=
  if d then a.2.2.2 else a.2.2.1

theorem answer_pack (L : Labeling G) (u : Addr) (d : Bool) :
    answer (G := G) (pack L u) d = L.reply u d := by cases d <;> rfl

def unpack (D : Addr → Data G) : Labeling G where
  state u := (D u).1
  offer u := (D u).2.1
  reply u := answer (G := G) (D u)

theorem pack_unpack (D : Addr → Data G) (u : Addr) :
    pack (unpack (G := G) D) u = D u := rfl

def paint (t : Tree G) (L : Labeling G) (u : Addr) : Cell G := (t u,pack L u)

def src (a : Cell G) := (G.source a.1 a.2.1 a.2.2.1.1).val
def tgt (a : Cell G) := G.lo + a.2.2.1.2.val

variable {V : Type} (q : Fin G.states) (test : ∀ {n}, Fin n → Cell G → FO V n)

def stepF (a : Cell G) (d : Bool) : FO V 1 :=
  let r := answer (G := G) a.2 d
  (truth (G.listed a.1 a.2.1 a.2.2.1.1 r)).conj
    (.ex (.conj (.child (Fin.succ 0) d 0)
      (checkAt (cells G) test 0 (fun z =>
        decide (G.dest a.1 a.2.1 a.2.2.1.1 r = (d,z.2.1))))))

def localF : FO V 0 :=
  FO.all (FO.some (cells G).elems fun a => (test 0 a).conj
    (((FO.root 0).implies (truth (decide (a.2.1 = q)))).conj
      ((truth (G.enabled a.1 a.2.1 a.2.2.1.1)).conj
        (FO.every Listing.bool.elems (stepF (G := G) test a)))))

def Consistent (t : Tree G) (L : Labeling G) :=
  ∀ u, (u = [] → L.state u = q) ∧ enabled t (L.pos u) (L.offer u) ∧
    ∀ d, listed t (L.pos u) (L.offer u) (L.reply u d) ∧
      nextPos t (L.pos u) (L.offer u) (L.reply u d) = L.pos (u++[d])

theorem localF_iff (s : Addr → V → Bool) (t : Tree G) (L : Labeling G)
    (good : ∀ n (r : Fin n → Addr) i x, (test i x).eval s r ↔ paint t L (r i) = x) :
    (localF (G := G) q test).eval s Fin.elim0 ↔ Consistent q t L := by
  simp only [localF,FO.eval_all,FO.eval_some,Listing.covers,true_and,FO.eval,
    good,exists_eq_left',FO.eval_implies,truth_iff,FO.eval_every,true_implies,stepF,
    checkAt_iff (cells G) test s (paint t L) good,decide_eq_true_eq]
  simp only [Fin.cases_zero,Fin.cases_succ,exists_eq_left',paint,answer_pack]
  simp [Consistent,pack,enabled,listed,nextPos,Labeling.pos,Prod.ext_iff]

end Cost.Sep
