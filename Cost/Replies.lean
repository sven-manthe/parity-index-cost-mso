import Cost.Forest
import Index.Numbering

namespace Cost.Multi.Game
open Index Index.Round Index.Selection Cost.Counter
variable {l : Nat} (G : Game l)

abbrev Mem := G.Order × Fin (G.slots+1)
def initial : G.Mem := (G.order₀,0)
def memories : Listing G.Mem := (orders (List.finRange G.digits)).prod (.fin _)
abbrev Row := G.Q → G.Mem → G.U → G.D × G.Mem
abbrev Table := Addr → G.Row
abbrev Side := G.P × G.Mem

def Valid (t : InputTree l) (T : G.Table) :=
  ∀ p : G.P, ∀ m a, G.enabledAt t p a → (∃ d, G.offeredAt t p a d) →
    G.offeredAt t p a (T p.1 p.2 m a).1

def answer (T : G.Table) (s : G.Side) (a : G.U) := T s.1.1 s.1.2 s.2 a
def after (t : InputTree l) (T : G.Table) (s : G.Side) (a : G.U) : G.Side :=
  (G.nextPos t s.1 a (G.answer T s a).1,(G.answer T s a).2)

variable {G} {t : InputTree l} {K h : Nat} {D : G.Defense t K}

namespace Layout
open Classical
noncomputable section

variable (L : Layout D h)
def decode (s : G.Side) : G.Occ :=
  if s.2.2.val = 0 then L.go s.1.1 (.seed s.1)
  else if found : ∃ x, L.pool s.1.1 x = s.2.2.val ∧
        (cfg D x).1 = s.1 ∧ (cfg D x).2.2.1 = s.2.1
    then found.choose else .seed s.1

def send (p : G.P) (y : G.Occ) : G.Mem :=
  let x := L.go p.1 y
  ((cfg D x).2.2.1,⟨L.pool p.1 x,Nat.lt_succ_of_le ((L.good p.1).cap x)⟩)

theorem read_sent {p : G.P} {y : G.Occ} (hy : L.inputs p.1 y) (atY : (cfg D y).1 = p) :
    L.decode (p,L.send p y) = L.go p.1 y := by
  let x := L.go p.1 y
  obtain ⟨live,atX,ord,_⟩ := L.routed hy atY
  have ne : L.pool p.1 x ≠ 0 := Nat.ne_of_gt live
  have ex : ∃ z, L.pool p.1 z = L.pool p.1 x ∧
        (cfg D z).1 = p ∧ (cfg D z).2.2.1 = (cfg D x).2.2.1 := ⟨x,rfl,atX,rfl⟩
  have same : state D x = state D ex.choose := by
    unfold state
    rw [ex.choose_spec.2.1,show (cfg D x).1 = p from atX,ex.choose_spec.2.2]
  have eq := (L.good p.1).unique x ex.choose live ex.choose_spec.1.symm same
  simp only [decode,send]
  dsimp only [x] at ne ex
  simp only [ne,ex,↓reduceIte,↓reduceDIte]
  exact eq.symm

def suggestion (s : G.Side) (a : G.U) : G.D := D.reply (cfg D (L.decode s)) a

def response (s : G.Side) (a : G.U) : G.D :=
  if G.offeredAt t s.1 a (L.suggestion s a) then L.suggestion s a
  else if ex : ∃ d, G.offeredAt t s.1 a d then ex.choose else 0

def table : G.Table := fun u q m a =>
  let s : G.Side := ((u,q),m)
  let d := L.response s a
  (d,L.send (G.nextPos t s.1 a d) (.extend (L.decode s) a))

theorem valid_table : G.Valid t L.table := by
  intro p m a _ has
  change G.offeredAt t p a (L.response (p,m) a)
  unfold response
  split
  · assumption
  · exact has.choose_spec

structure Aligned (s : G.Side) : Prop where
  live : L.pool s.1.1 (L.decode s) > 0
  pos : (cfg D (L.decode s)).1 = s.1
  order : (cfg D (L.decode s)).2.2.1 = s.2.1

theorem entry (pos : 0 < K) {p : G.P} (big : ¬G.Wins t (G.correction K) p) :
    L.Aligned (p,G.initial) ∧
    Routes K (G.margin h) G.digits 0 (raw D (L.decode (p,G.initial))) := by
  have hy : L.inputs p.1 (.seed p) := by
    refine ⟨⟨rfl,required pos big,?_,fun _ impossible => by cases impossible⟩,fun _ e => by cases e⟩
    exact Nat.pow_pos pos
  obtain ⟨live,atX,ord,rt⟩ := L.routed (p := p) hy rfl
  have eq : L.decode (p,G.initial) = L.go p.1 (.seed p) := by simp [decode,initial]
  refine ⟨⟨eq.symm ▸ live,?_,?_⟩,?_⟩
  · rw [eq]; exact atX
  · rw [eq]; exact ord
  · rw [eq]; exact rt


def child (s : G.Side) (a : G.U) : G.Occ := .extend (L.decode s) a

variable {L} {s : G.Side} {a : G.U}
theorem Aligned.edge (al : L.Aligned s) (en : G.enabledAt t s.1 a) :
    G.offeredAt t s.1 a (G.answer L.table s a).1 ∧
    Game.edge D (cfg D (L.decode s)) (cfg D (L.child s a)) ∧
    cfg D (L.child s a) = advance t (G.compressed K) (cfg D (L.decode s)) a
      (G.answer L.table s a).1 := by
  have el := L.eligible al.live
  have ok : (board t (G.compressed K)).legal (cfg D (L.decode s)) a :=
    ⟨el.safe,by rwa [al.pos]⟩
  have valid : G.offeredAt t (cfg D (L.decode s)).1 a (L.suggestion s a) :=
    Classical.byContradiction fun no => D.done _ _ el.lose ok no trivial
  have step : Game.edge D (cfg D (L.decode s)) (cfg D (L.child s a)) :=
    ⟨el.lose,a,ok,fun stop => stop valid,rfl⟩
  rw [al.pos] at valid
  have reply : (G.answer L.table s a).1 = L.suggestion s a := by
    change L.response s a = _
    simp [response,valid]
  rw [reply]
  exact ⟨valid,step,rfl⟩

theorem Aligned.actual (al : L.Aligned s) (en : G.enabledAt t s.1 a) :
    let op := G.opAt t s.1 a (G.answer L.table s a).1
    let x := L.decode s
    let y := L.child s a
    (cfg D y).1 = (G.after t L.table s a).1 ∧
    (cfg D y).2.1 = G.prAt t s.1 a (G.answer L.table s a).1 ∧
    (cfg D y).2.2.1 = Counter.next s.2.1 op ∧
    raw D y = Counter.advance K (raw D x) (emit op s.2.1.val) := by
  simp only [raw,(al.edge en).2.2,advance,al.pos,compressed,al.order,after,and_self]


theorem Aligned.arrival (al : L.Aligned s) (en : G.enabledAt t s.1 a)
    (lt : raw D (L.child s a) < K^G.digits) :
    let p := G.after t L.table s a
    let y := L.child s a
    L.inputs p.1.1 y ∧ L.decode p = L.go p.1.1 y ∧ L.Aligned p ∧
      p.2.1 = (cfg D y).2.2.1 ∧
      Routes K (G.margin h) G.digits (raw D y) (raw D (L.decode p)) := by
  let p := G.after t L.table s a
  let y := L.child s a
  obtain ⟨loss,u,ok,live,eq⟩ := (al.edge en).2.1
  have nextLoss : G.Lost t K (cfg D y) := eq.symm ▸ D.step _ _ loss ok live
  have atY : (cfg D y).1 = p.1 := (al.actual en).1
  have hy : L.inputs p.1.1 y := by
    refine ⟨⟨congrArg Prod.fst atY,nextLoss,lt,?_⟩,?_⟩
    · intro z par
      change some (L.decode s) = some z at par
      cases par
      exact (al.edge en).2.1
    · intro z par
      change some (L.decode s) = some z at par
      cases par
      unfold p after nextPos
      simp only [prev_child]
      exact al.live
  have rd : L.decode p = L.go p.1.1 y := L.read_sent hy atY
  obtain ⟨present,atX,ord,rt⟩ := L.routed hy atY
  have order : p.2.1 = (cfg D y).2.2.1 := ord
  exact ⟨hy,rd,⟨rd.symm ▸ present,rd.symm ▸ atX,by rw [rd,order]; exact ord⟩,order,
    by rw [rd]; exact rt⟩

end
end Layout
end Cost.Multi.Game
