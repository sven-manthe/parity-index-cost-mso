import Cost.GenericPath
import Index.Thresholds

/-! Tests of a fixed finite game table are compiled by enumerating the
possible source labels and, for state agreement, the target labels. -/
namespace Cost.Generic
open Index Index.Factor
open Cost.Game

variable (G : Game)

abbrev Row := Fin G.states → G.Move → G.Reply × Bool
abbrev Instructions := Fin G.states × G.Move
abbrev Local := Fin G.letters × Row G × Instructions G

inductive Name where
  | input : Fin G.letters → Name
  | row : Row G → Name
  | instruction : Instructions G → Name
  | active : Name
  | mark : Name

def rowListing : Listing (Row G) :=
  (Listing.fin G.states).func ((Listing.fin G.moves).func ((Listing.fin (G.replies+1)).prod .bool))

def locals : Listing (Local G) :=
  (Listing.fin G.letters).prod ((rowListing G).prod ((Listing.fin G.states).prod (Listing.fin G.moves)))

def readLocal (t : G.Tree) (T : G.Table) (state : Addr → Fin G.states) (move : Addr → G.Move)
    (u : Addr) : Local G :=
  (t u,fun q a => (T.reply (u,q) a,T.flag (u,q) a),state u,move u)

def labels (L : Addr → Local G) (active mark : Addr → Bool) (u : Addr) : Name G → Bool
  | .input k => decide ((L u).1 = k)
  | .row r => by
      letI : DecidableEq (G.Move → G.Reply × Bool) := Listing.decFunc (.fin _)
      letI : DecidableEq (Row G) := Listing.decFunc (.fin _)
      exact decide ((L u).2.1 = r)
  | .instruction i => decide ((L u).2.2 = i)
  | .active => active u
  | .mark => mark u

namespace Local
variable {G}

abbrev letter (z : Local G) := z.1
abbrev state (z : Local G) := z.2.2.1
abbrev move (z : Local G) := z.2.2.2
abbrev row (z : Local G) := z.2.1
abbrev reply (z : Local G) := (z.row z.state z.move).1
abbrev edge (z : Local G) := G.edge z.letter z.state z.move z.reply

def mark (z : Local G) := decide (z.edge.2.2 = Op.pay) && (z.row z.state z.move).2
def live (z : Local G) := G.enabled z.letter z.state z.move && G.offered z.letter z.state z.move z.reply
def stop (z : Local G) :=
  G.enabled z.letter z.state z.move &&
    !((List.finRange (G.replies+1)).any (G.offered z.letter z.state z.move))

end Local

section Formulas
variable {n : Nat} {G}

def reads (i : Fin n) (z : Local G) : FO (Name G) n :=
  (FO.member i (Name.input z.1)).conj
    ((FO.member i (Name.row z.2.1)).conj (.member i (Name.instruction z.2.2)))

theorem reads_iff (L : Addr → Local G) (p m : Addr → Bool) (i : Fin n) (z : Local G)
    (ρ : Fin n → Addr) :
    (reads i z).eval (labels G L p m) ρ ↔ L (ρ i) = z := by
  simp only [reads,FO.eval,labels,decide_eq_true_eq]
  exact ⟨fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2),fun h => by rw [h]; simp⟩

def test1 (i : Fin n) (ok : Local G → Bool) : FO (Name G) n :=
  FO.some ((locals G).elems.filter ok) (reads i)

def test2 (i j : Fin n) (ok : Local G → Local G → Bool) : FO (Name G) n :=
  FO.some ((locals G).elems)
    (fun z => (reads i z).conj (test1 j (ok z)))

theorem test1_iff (L : Addr → Local G) (p m : Addr → Bool) (i : Fin n) (ok : Local G → Bool)
    (ρ : Fin n → Addr) :
    (test1 i ok).eval (labels G L p m) ρ ↔ ok (L (ρ i)) = true := by
  simp [test1,reads_iff,List.mem_filter,(locals G).covers]

theorem test2_iff (L : Addr → Local G) (p m : Addr → Bool) (i j : Fin n)
    (ok : Local G → Local G → Bool) (ρ : Fin n → Addr) :
    (test2 i j ok).eval (labels G L p m) ρ ↔ ok (L (ρ i)) (L (ρ j)) = true := by
  simp [test2,FO.eval,reads_iff,test1_iff,(locals G).covers]

def nextF (i j : Fin n) : FO (Name G) n :=
  ((test1 i (fun z => ! z.edge.1)).conj (.child i false j)).disj
    ((test1 i (fun z => z.edge.1)).conj (.child i true j))

def liveF (i : Fin n) : FO (Name G) n :=
  (test1 i Local.live).conj (.ex ((nextF i.succ 0).conj
    (test2 i.succ 0 (fun z x => decide (x.state = z.edge.2.1)))))

def clearF (i : Fin n) : FO (Name G) n :=
  (liveF i).conj (test1 i Local.mark).neg

def startF (q : Fin G.states) : FO (Name G) 0 :=
  .ex ((FO.root 0).conj (test1 0 (fun z => decide (z.state = q))))

def initialF (i : Fin n) : FO (Name G) n :=
  FO.all ((FO.strict 0 i.succ).implies
    ((clearF 0).conj (.ex ((nextF 1 0).conj (.ancestor 0 i.succ.succ)))))

def countedF (v x : Fin n) : FO (Name G) n :=
  .ex ((FO.ancestor 0 v.succ).conj ((test1 0 (fun z => decide (z.edge.2.2 = Op.pay))).conj
    ((nextF 0 x.succ).conj (FO.all
      (((FO.strict 1 0).conj (.ancestor 0 v.succ.succ)).implies
        (test1 0 (fun z => decide (z.edge.2.2 ≠ Op.reset))))))))

def emptyF : FO (Name G) 0 := FO.all ((FO.member 0 Name.mark).neg)

def haltF : FO (Name G) 0 := .ex ((test1 0 Local.stop).conj (initialF 0))

def payF : FO (Name G) 0 :=
  .ex ((initialF 0).conj ((liveF 0).conj ((test1 0 Local.mark).conj (FO.all
    (((FO.member 0 Name.mark).implies (countedF 1 0)).conj
      ((countedF 1 0).implies (.member 0 Name.mark)))))))

def quietF : FO (Name G) 0 :=
  (FO.ex ((FO.root 0).conj (.member 0 Name.active))).conj
    (.ex (FO.all ((FO.member 0 Name.active).implies
      ((clearF 0).conj ((FO.ex ((nextF 1 0).conj (.member 0 Name.active))).conj
        ((FO.strict 0 1).neg.implies (test1 0 (fun z => decide (z.edge.2.2 = Op.skip)))))))))

def pathF (q : Fin G.states) : FO (Name G) 0 :=
  (startF q).conj (((haltF (G := G)).conj emptyF).disj
    (payF.disj ((quietF (G := G)).conj emptyF)))

end Formulas

section Correct
variable {G : Game} (t : G.Tree) (T : G.Table) (state : Addr → Fin G.states) (move : Addr → G.Move)
  (p m : Addr → Bool)

private abbrev sem := labels G (readLocal G t T state move) p m

local notation "S" => sem t T state move p m

private theorem nextF_iff {n : Nat} (i j : Fin n) (ρ : Fin n → Addr) :
    (nextF (G := G) i j).eval S ρ ↔ next t T state move (ρ i) = ρ j := by
  simp only [nextF,FO.eval,test1_iff,readLocal,next,target,dest,reply]
  cases (G.edge (t (ρ i)) (state (ρ i)) (move (ρ i))
    (T.reply (source state (ρ i)) (move (ρ i)))).1 <;> simp

private theorem test_mark_iff {n : Nat} (i : Fin n) (ρ : Fin n → Addr) :
    (test1 i Local.mark).eval S ρ ↔ Marked t T (source state (ρ i)) (move (ρ i)) := by
  rw [test1_iff]
  change ((decide (action t T (source state (ρ i)) (move (ρ i)) = Op.pay)) &&
    T.flag (source state (ρ i)) (move (ρ i))) = true ↔ _
  simp only [Bool.and_eq_true,decide_eq_true_eq,Marked]

private theorem test_op_iff {n : Nat} (i : Fin n) (ρ : Fin n → Addr) (o : Op) :
    (test1 i (fun z => decide (z.edge.2.2 = o))).eval S ρ ↔
      action t T (source state (ρ i)) (move (ρ i)) = o := by
  rw [test1_iff]
  exact decide_eq_true_iff

private theorem test_not_reset_iff {n : Nat} (i : Fin n) (ρ : Fin n → Addr) :
    (test1 i (fun z => decide (z.edge.2.2 ≠ Op.reset))).eval S ρ ↔
      action t T (source state (ρ i)) (move (ρ i)) ≠ Op.reset := by
  rw [test1_iff]
  exact decide_eq_true_iff

private theorem test_stop_iff {n : Nat} (i : Fin n) (ρ : Fin n → Addr) :
    (test1 i Local.stop).eval S ρ ↔ StopAt t state move (ρ i) := by
  rw [test1_iff]
  change (G.enabled (t (ρ i)) (state (ρ i)) (move (ρ i)) &&
    !((List.finRange (G.replies+1)).any (G.offered (t (ρ i)) (state (ρ i)) (move (ρ i))))) = true ↔ _
  unfold StopAt
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_finRange, true_and,
    legal, Game.listed]

private theorem liveF_iff {n : Nat} (i : Fin n) (ρ : Fin n → Addr) :
    (liveF (G := G) i).eval S ρ ↔ LiveAt t T state move (ρ i) := by
  simp only [liveF,FO.eval,test1_iff,nextF_iff,test2_iff,Local.live,readLocal,
    Bool.and_eq_true,Fin.cases_zero,Fin.cases_succ]
  change ((legal t (source state (ρ i)) (move (ρ i)) ∧ Game.listed t (source state (ρ i)) (move (ρ i))
    (reply T state move (ρ i))) ∧ (∃ a : Addr, next t T state move (ρ i) = a ∧
      decide (state a = (target t T state move (ρ i)).2) = true)) ↔ _
  simp only [decide_eq_true_eq,exists_eq_left',LiveAt,and_assoc]

private theorem clearF_iff {n : Nat} (i : Fin n) (ρ : Fin n → Addr) :
    (clearF (G := G) i).eval S ρ ↔ ClearAt t T state move (ρ i) := by
  simp [clearF,FO.eval,liveF_iff,test_mark_iff,ClearAt]

private theorem fin_one {n : Nat} (ρ : Fin (n+1) → Addr) (u : Addr) :
    Fin.cases u ρ (1 : Fin (n+2)) = ρ 0 := rfl

private theorem startF_iff (q : Fin G.states) (ρ : Fin 0 → Addr) :
    (startF q).eval S ρ ↔ state [] = q := by
  simp only [startF,FO.eval,test1_iff,Fin.cases_zero,exists_eq_left]
  exact decide_eq_true_iff

private theorem initialF_iff {n : Nat} (i : Fin n) (ρ : Fin n → Addr) :
    (initialF (G := G) i).eval S ρ ↔ InitialPart t T state move (ρ i) := by
  simp only [initialF,FO.eval_all,FO.eval_implies,FO.eval_strict,FO.eval,clearF_iff,nextF_iff,
    Fin.cases_zero,Fin.cases_succ,fin_one]
  constructor
  · intro h u uv
    obtain ⟨clear,x,rfl,pre⟩ := h u uv
    exact ⟨clear,pre⟩
  · intro h u uv
    exact ⟨(h u uv).1,_,rfl,(h u uv).2⟩

private theorem countedF_iff {n : Nat} (i j : Fin n) (ρ : Fin n → Addr) :
    (countedF (G := G) i j).eval S ρ ↔ CountedAt t T state move (ρ i) (ρ j) := by
  simp only [countedF,FO.eval,FO.eval_all,FO.eval_implies,FO.eval_strict,test_op_iff,nextF_iff,
    test_not_reset_iff,Fin.cases_zero,Fin.cases_succ,fin_one,CountedAt,and_imp]
  exact exists_congr fun u => and_congr_right (fun _ => and_congr_right (fun _ => and_congr eq_comm Iff.rfl))

theorem pathF_iff (q : Fin G.states) (ρ : Fin 0 → Addr) :
    (pathF q).eval S ρ ↔
      Annotation t T state move q (fun u => m u = true) (fun u => p u = true) := by
  simp only [pathF,haltF,payF,quietF,emptyF,FO.eval,FO.eval_all,FO.eval_implies,FO.eval_strict,
    startF_iff,test_stop_iff,initialF_iff,countedF_iff,liveF_iff,test_mark_iff,test_op_iff,clearF_iff,
    nextF_iff,Fin.cases_zero,fin_one,labels,Annotation]
  simp only [exists_eq_left,exists_eq_left']
  constructor
  · rintro ⟨start,(⟨⟨v,stop,pre⟩,emp⟩|⟨v,pre,live,mark,count⟩|⟨⟨root,v,branch⟩,emp⟩)⟩
    · exact ⟨start,.inl ⟨v,stop,pre,emp⟩⟩
    · exact ⟨start,.inr (.inl ⟨v,pre,live,mark,fun u => ⟨(count u).1,(count u).2⟩⟩)⟩
    · exact ⟨start,.inr (.inr ⟨v,root,branch,emp⟩)⟩
  · rintro ⟨start,(⟨v,stop,pre,emp⟩|⟨v,pre,live,mark,count⟩|⟨v,root,branch,emp⟩)⟩
    · exact ⟨start,.inl ⟨⟨v,stop,pre⟩,emp⟩⟩
    · exact ⟨start,.inr (.inl ⟨v,pre,live,mark,fun u => ⟨(count u).mp,(count u).mpr⟩⟩)⟩
    · exact ⟨start,.inr (.inr ⟨⟨root,v,branch⟩,emp⟩)⟩

theorem pathMSO_iff (q : Fin G.states) :
    (pathF q).compile.eval (FO.singleEnv S Fin.elim0) ↔
      Annotation t T state move q (fun u => m u = true) (fun u => p u = true) :=
  (FO.compile_iff ..).trans (pathF_iff ..)

end Correct
end Cost.Generic
