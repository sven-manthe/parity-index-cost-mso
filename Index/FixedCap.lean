import Index.Labeling

/-! A local certificate at a fixed cap. The safety part can be
checked using finite annotations propagated from parent to child.
Both directions receive the same counter update. -/
namespace Index.Factor.Labeling
variable {G : Game} {q : Fin G.states} {t : Tree G} {h : Nat} {L : Labeling G}

def update (t : Tree G) (h : Nat) (L : Labeling G) (a : Addr)
    (s : Greedy.Monitor G h) : Greedy.Monitor G h :=
  Greedy.transition h s (G.source (t a) (L.state a) (L.offer a).1) (L.offer a).2

def computed (t : Tree G) (h : Nat) (L : Labeling G) (a : Addr) :=
  (L.past a).foldl (Greedy.read t h) (Greedy.initial G h)

theorem propagate (a : Addr) (d : Bool) :
    computed t h L (a++[d]) = update t h L a (computed t h L a) := by
  rw [computed,child,List.foldl_append]
  rfl

structure LocalRun (t : Tree G) (q : Fin G.states) (h : Nat) (L : Labeling G)
    (s : Addr → Greedy.Monitor G h) : Prop where
  root : L.state [] = q
  enabledAt : ∀ a, enabled t (L.pos a) (L.offer a)
  listedAt : ∀ a d, listed t (L.pos a) (L.offer a) (L.reply a d)
  next : ∀ a d, nextPos t (L.pos a) (L.offer a) (L.reply a d) = L.pos (a++[d])
  init : s [] = Greedy.initial G h
  step : ∀ a d, s (a++[d]) = update t h L a (s a)
  test : ∀ a, Greedy.accepts h (s a) = true
  parity : ∀ δ, Parity (L.ray δ)

theorem LocalRun.valid {s : Addr → Greedy.Monitor G h} (r : LocalRun t q h L s) :
    Valid t q h L := by
  refine ⟨r.root,r.enabledAt,r.listedAt,r.next,?_,r.parity⟩
  have eq (a : Addr) : s a = computed t h L a := by
    induction a using snocInd with
    | nil => exact r.init
    | snoc a d ih => rw [r.step,ih,propagate]
  intro a
  apply (Greedy.check_iff ..).mp
  change Greedy.accepts h (computed t h L a) = true
  rw [← eq]
  exact r.test a

theorem Valid.localRun (v : Valid t q h L) :
    LocalRun t q h L (computed t h L) :=
  ⟨v.root,v.enabledAt,v.listedAt,v.next,rfl,propagate,
    fun a => (Greedy.check_iff ..).mpr (v.safe a),v.accepts⟩

theorem fixed_cap (bin : Binary t) :
    (∃ L s, LocalRun t q h L s) ↔ EveWins t ([],q) h := by
  rw [← iff_win bin]
  exact ⟨fun ⟨L,_,r⟩ => ⟨L,r.valid⟩,fun ⟨L,v⟩ => ⟨L,_,v.localRun⟩⟩

end Index.Factor.Labeling
