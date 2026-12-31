import Cost.AlternatingB
import Cost.Table

/-! The private game on a joint input is a one-counter alternating
B-co-Büchi machine. Unpack its incoming reset bit as priority.
The input map allows a finite decoration to be supplied directly. -/
namespace Cost.Game
open Index
variable {l : Nat} (G : Cost.Game) (label : Fin l → Fin G.letters)

def actionB : Op → BOp
  | .skip => .hold
  | .pay => .incrementCheck
  | .reset => .clear

def flag (o : Op) : Fin 2 := ⟨(decide (o = .reset)).toNat,by cases o <;> decide⟩

def multi : Multi.Game l where
  states := G.states
  actions := G.moves
  replies := G.replies
  digits := 1
  pairs := 0
  enabled x := G.enabled (label x)
  offered x := G.offered (label x)
  dir x q a d := (G.edge (label x) q a d).1
  target x q a d := (G.edge (label x) q a d).2.1
  color x q a d := flag (G.edge (label x) q a d).2.2
  ops x q a d _ := actionB (G.edge (label x) q a d).2.2

def alternating (root : Fin G.states) : AlternatingB l := ⟨G.multi label,root⟩

abbrev W := (G.multi label).V (G.multi label).Counts

def unpack (v : G.Vertex) : G.W label := (v.1,⟨v.2 % 2,by omega⟩,fun _ => v.2 / 2)

def pack (w : G.W label) : G.Vertex := (w.1,2 * w.2.2 ⟨0,by dsimp [multi]; decide⟩ + w.2.1.val)

theorem unpack_advance (t : InputTree l) (b : Nat) (v : G.Vertex) (a : G.Move) (r : G.Reply) :
    G.unpack label (advance (fun u => label (t u)) v a r) =
      Multi.Game.advance t ((G.multi label).original b) (G.unpack label v) a r := by
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) ?_)
  · change (op (fun u => label (t u)) v.1 a r).pack v.2 % 2 =
      (flag (op (fun u => label (t u)) v.1 a r)).val
    dsimp [Op.pack,flag]
    cases decide (_ = Op.reset) <;> simp <;> omega
  · funext i
    change (op (fun u => label (t u)) v.1 a r).pack v.2 / 2 =
      (actionB (op (fun u => label (t u)) v.1 a r)).apply (v.2 / 2)
    rw [Op.charge]
    cases op (fun u => label (t u)) v.1 a r <;> rfl

theorem pack_charge (w : G.W label) :
    (G.pack label w).2 / 2 = w.2.2 ⟨0,by dsimp [multi]; decide⟩ ∧
    (G.pack label w).2 % 2 = w.2.1.val := by
  have h : w.2.1.val < 2 := w.2.1.isLt
  dsimp only [pack]
  omega

theorem pack_advance (t : InputTree l) (b : Nat) (w : G.W label) (a : G.Move) (r : G.Reply) :
    G.pack label (Multi.Game.advance t ((G.multi label).original b) w a r) =
      advance (fun u => label (t u)) (G.pack label w) a r := by
  refine Prod.ext rfl ?_
  let o := op (fun u => label (t u)) w.1 a r
  change 2 * (actionB o).apply (w.2.2 ⟨0,by dsimp [multi]; decide⟩) + (flag o).val =
    o.pack (G.pack label w).2
  rw [Op.pack,(G.pack_charge label w).1]
  cases o <;> rfl

theorem alternating_iff (root : Fin G.states) (t : InputTree l) (b : Nat) :
    (G.alternating label root).low t b ↔ G.Wins (fun u => label (t u)) b ([],root) := by
  change (G.multi label).Wins t b ([],root) ↔ _
  constructor
  · rintro ⟨P,x,init⟩
    refine ⟨⟨P.S,fun s => G.pack label (P.pos s),P.play,P.update,?_,fun _ _ _ => trivial,?_,?_⟩,
      x,?_⟩
    · intro s
      refine ⟨?_,(P.legal s).2⟩
      change (G.pack label (P.pos s)).2 / 2 ≤ b
      erw [(G.pack_charge label (P.pos s)).1]
      exact (P.legal s).1 _
    · intro s r h
      rw [P.step _ _ h]
      exact G.pack_advance label t b _ _ _
    · intro s d ns st i
      change MaxEven (fun n => (G.pack label (P.pos (s n))).2 % 2)
      rw [funext (fun n => (G.pack_charge label (P.pos (s n))).2)]
      exact P.inf s d ns st i
    · change G.pack label (P.pos x) = _
      rw [init]
      rfl
  · rintro ⟨P,x,init⟩
    refine ⟨⟨P.S,fun s => G.unpack label (P.pos s),P.play,P.update,
      fun s => ⟨fun _ => (P.legal s).1,(P.legal s).2⟩,fun _ _ _ => trivial,?_,
      fun s d ns st i => P.inf s d ns st i⟩,x,?_⟩
    · intro s r h
      rw [P.step _ _ h]
      exact G.unpack_advance label t b _ _ _
    · change G.unpack label (P.pos x) = _
      rw [init]
      simp [unpack,Multi.Game.start]
      exact Prod.ext rfl (Prod.ext (Fin.ext rfl) rfl)

end Cost.Game
