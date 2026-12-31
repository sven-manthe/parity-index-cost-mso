import Index.Automaton
import Index.FixedCap

/-! Compilation of local fixed-cap certificates into finite automata. -/
namespace Index.Factor
open Odd

private structure CapState (G : Game) (h : Nat) where
  state : Fin G.states
  offer : Offer G
  left : Reply G
  right : Reply G
  monitor : Greedy.Monitor G h

private def CapState.reply {G : Game} {h : Nat} (s : CapState G h) (d : Bool) : Reply G :=
  if d then s.right else s.left

private def capStates (G : Game) (h : Nat) : List (CapState G h) :=
  (List.finRange G.states).flatMap fun q =>
  (List.finRange G.moves).flatMap fun m =>
  (List.finRange (G.width+1)).flatMap fun l =>
  (List.finRange G.replies).flatMap fun r₀ =>
  (List.finRange G.replies).flatMap fun r₁ =>
  (Greedy.states G h).map fun s => ⟨q,(m,l),r₀,r₁,s⟩

private theorem capStates_mem {G : Game} {h : Nat} (s : CapState G h) :
    s ∈ capStates G h := by
  rcases s with ⟨q,⟨m,l⟩,r₀,r₁,s⟩
  simp only [capStates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  exact ⟨q,m,l,r₀,r₁,s,Greedy.mem_states h s,rfl⟩

private def capState {G : Game} {h : Nat} (i : Fin (capStates G h).length) : CapState G h :=
  (capStates G h).get i

private def capInit {G : Game} {h : Nat} (q : Fin G.states) (s : CapState G h) : Bool :=
  decide (s.state = q) && decide (s.monitor = Greedy.initial G h)

private def capStep {G : Game} {h : Nat} (a : Fin G.letters) (s : CapState G h) :=
  Greedy.transition h s.monitor (G.source a s.state s.offer.1) s.offer.2

private def capChild {G : Game} {h : Nat} (a : Fin G.letters)
    (s : CapState G h) (d : Bool) (x : CapState G h) : Bool :=
  G.listed a s.state s.offer.1 (s.reply d) &&
  decide (G.dest a s.state s.offer.1 (s.reply d) = (d,x.state)) &&
  decide (x.monitor = capStep a s)

private def capDelta {G : Game} {h : Nat} (a : Fin G.letters) (s x y : CapState G h) : Bool :=
  G.enabled a s.state s.offer.1 && Greedy.accepts h s.monitor &&
  capChild a s false x && capChild a s true y

/-- State assignments guess the whole offer and the two actual replies.
Both children receive the monitor update for the completed step. -/
def capAut (G : Game) (q : Fin G.states) (h : Nat) : Aut G.letters where
  states := (capStates G h).length
  initial i := capInit q (capState i)
  priority i := G.lo + (capState i).offer.2.val
  delta a i j k := capDelta a (capState i) (capState j) (capState k)

theorem cap_size (G : Game) (q : Fin G.states) (h : Nat) :
    (capAut G q h).states = G.states * G.moves * (G.width+1) * G.replies * G.replies *
      (4*(h+1)+1) ^ (G.colors*(G.width+1)) := by
  simp [capAut, capStates, List.length_flatMap, List.map_const', List.sum_replicate_nat,
    Greedy.states_length, Nat.mul_assoc]

theorem cap_inside (G : Game) (q : Fin G.states) (h : Nat) :
    (capAut G q h).inside G.lo G.width := by
  intro i
  have b := (capState (G := G) (h := h) i).offer.2.isLt
  change G.lo ≤ G.lo + (capState (G := G) (h := h) i).offer.2.val ∧
    G.lo + (capState (G := G) (h := h) i).offer.2.val ≤ G.lo + G.width
  constructor <;> omega

private theorem capInit_iff {G : Game} {h : Nat} {q : Fin G.states} {s : CapState G h} :
    capInit q s = true ↔ s.state = q ∧ s.monitor = Greedy.initial G h := by
  simp [capInit]

private theorem capChild_iff {G : Game} {h : Nat} {a : Fin G.letters}
    {s x : CapState G h} {d : Bool} :
    capChild a s d x = true ↔
      G.listed a s.state s.offer.1 (s.reply d) = true ∧
      G.dest a s.state s.offer.1 (s.reply d) = (d,x.state) ∧
      x.monitor = capStep a s := by
  simp [capChild, and_assoc]

private theorem capDelta_iff {G : Game} {h : Nat} {a : Fin G.letters} {s x y : CapState G h} :
    capDelta a s x y = true ↔ G.enabled a s.state s.offer.1 = true ∧
      Greedy.accepts h s.monitor = true ∧
      ∀ d : Bool, capChild a s d (if d then y else x) = true := by
  simp [capDelta, Bool.forall_bool, and_assoc]

private def capLabeling {G : Game} {h : Nat} (S : Addr → CapState G h) : Labeling G :=
  ⟨fun a => (S a).state, fun a => (S a).offer, fun a => (S a).reply⟩

private theorem next_iff {G : Game} {t : Tree G} {h : Nat} (S : Addr → CapState G h)
    (a : Addr) (d : Bool) :
    nextPos t ((capLabeling S).pos a) ((S a).offer) ((S a).reply d) =
      (capLabeling S).pos (a++[d]) ↔
    G.dest (t a) (S a).state (S a).offer.1 ((S a).reply d) = (d,(S (a++[d])).state) := by
  simp [nextPos, capLabeling, Labeling.pos, Prod.ext_iff]

private theorem cap_local_iff {G : Game} {t : Tree G} {h : Nat} {q : Fin G.states}
    (S : Addr → CapState G h) :
    Labeling.LocalRun t q h (capLabeling S) (fun a => (S a).monitor) ↔
      capInit q (S []) = true ∧
      (∀ a, capDelta (t a) (S a) (S (a++[false])) (S (a++[true])) = true) ∧
      ∀ δ : Word.Ray, MaxEven (fun i => G.lo + (S (pref δ i)).offer.2.val) := by
  rw [capInit_iff]
  constructor
  · intro r
    refine ⟨⟨r.root,r.init⟩,fun a => capDelta_iff.mpr ⟨r.enabledAt a,r.test a,?_⟩,r.parity⟩
    have children (d : Bool) : capChild (t a) (S a) d (S (a++[d])) = true :=
      capChild_iff.mpr ⟨r.listedAt a d,(next_iff S a d).mp (r.next a d),r.step a d⟩
    intro d
    cases d
    · exact children false
    · exact children true
  · rintro ⟨⟨root,init⟩,delta,parity⟩
    have children (a : Addr) (d : Bool) : capChild (t a) (S a) d (S (a++[d])) = true := by
      have c := (capDelta_iff.mp (delta a)).2.2 d
      cases d <;> exact c
    exact ⟨root,fun a => (capDelta_iff.mp (delta a)).1,
      fun a d => (capChild_iff.mp (children a d)).1,
      fun a d => (next_iff S a d).mpr (capChild_iff.mp (children a d)).2.1,
      init,fun a d => (capChild_iff.mp (children a d)).2.2,
      fun a => (capDelta_iff.mp (delta a)).2.1,parity⟩

theorem cap_iff {G : Game} {t : Tree G} (bin : Binary t) (q : Fin G.states) (h : Nat) :
    (capAut G q h).accepts t ↔ EveWins t ([],q) h := by
  rw [← Labeling.fixed_cap bin]
  constructor
  · rintro ⟨ρ,⟨init,delta⟩,parity⟩
    exact ⟨_,_,(cap_local_iff (fun a => capState (ρ a))).mpr ⟨init,delta,parity⟩⟩
  · rintro ⟨L,s,r⟩
    let S (a : Addr) : CapState G h := ⟨L.state a,L.offer a,L.reply a false,L.reply a true,s a⟩
    have H (a : Addr) : ∃ i : Fin (capStates G h).length, capState i = S a :=
      List.mem_iff_get.mp (capStates_mem (S a))
    let ρ (a : Addr) := Classical.choose (H a)
    have eq (a : Addr) : capState (ρ a) = S a := Classical.choose_spec (H a)
    have lab : capLabeling S = L := by
      cases L
      unfold capLabeling S
      congr
      funext a d
      cases d <;> rfl
    have cert : Labeling.LocalRun t q h (capLabeling S) (fun a => (S a).monitor) := by
      rw [lab]
      exact r
    obtain ⟨init,delta,parity⟩ := (cap_local_iff S).mp cert
    refine ⟨ρ,⟨?_,?_⟩,?_⟩
    · change capInit q (capState (ρ [])) = true
      simpa only [eq] using init
    · intro a
      change capDelta (t a) (capState (ρ a)) (capState (ρ (a++[false])))
        (capState (ρ (a++[true]))) = true
      simpa only [eq] using delta a
    · intro δ
      change MaxEven (fun i => G.lo + (capState (ρ (pref δ i))).offer.2.val)
      simpa only [eq] using parity δ

end Index.Factor
