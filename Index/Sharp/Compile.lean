import Index.Sharp.Control

/-! Compile a finite S transducer and transfer its two threshold
comparisons to equivalence and history determinism of the word table. -/
namespace Index.Sharp.Trans
open Factor

variable {X : Type} (T : Trans X)

theorem sCount_step (op : Nat → SOp) (i : Nat) :
    sCount op (i+1) = advance (op i) (sCount op i) := by
  rw [sCount]
  cases op i <;> rfl

/-- Each stream of numbered moves determines a trace. If counters
have repeated names in the listing, all copies follow the same updates. -/
theorem decode (s : Nat → X) (w : Nat → T.toWord.Out) :
    ∃ u q v p, T.Trace s u q v p ∧ (∀ i, u i = T.choices.read (w i)) ∧
      ∀ k, T.toWord.high s w k ↔ T.Checks s u q v k ∧ MaxEven p := by
  letI := T.eqQ
  let u := fun i => T.choices.read (w i)
  let q := fun i => T.states.read (T.toWord.state s w i)
  let p := fun i => (T.step (q i) (s i) (u i)).2.1
  let v := fun i c => sCount (fun j => (T.step (q j) (s j) (u j)).2.2 c) i
  refine ⟨u, q, v, p, ⟨?_, fun _ => rfl, ?_, ?_, fun _ => rfl⟩, fun _ => rfl, fun k => ?_⟩
  · exact T.states.read_code T.start
  · intro i
    exact T.states.read_code _
  · intro i c
    exact sCount_step (fun j => (T.step (q j) (s j) (u j)).2.2 c) i
  · constructor
    · rintro ⟨_, even, checks⟩
      refine ⟨?_, even⟩
      intro i c
      obtain ⟨j,rfl⟩ := T.counters.onto c
      exact checks j i
    · rintro ⟨checks, even⟩
      exact ⟨fun _ => rfl, even, fun c i => checks i (T.counters.read c)⟩

/-- Replay the resolver up to the next letter. -/
def simulate (k : Nat) (xs : List X) : T.Q × (T.C → Nat) :=
  xs.foldl (fun (z : T.Q × (T.C → Nat)) x =>
    let t := T.step z.1 x (T.greedy k z.1 x z.2)
    (t.1, fun c => advance (t.2.2 c) (z.2 c))) (T.start, fun _ => 0)

def resolver (k : Nat) (xs : List X) (x : X) : T.toWord.Out :=
  letI := T.eqU
  let z := T.simulate k xs
  T.choices.code (T.greedy k z.1 x z.2)

theorem follows {s : Nat → X} {u : Nat → T.U} {q : Nat → T.Q}
    {v : Nat → T.C → Nat} {p : Nat → Nat} {k : Nat}
    (tr : T.Trace s u q v p)
    (moves : ∀ i, u i = T.choices.read (T.resolver k (Odd.pref s i) (s i))) :
    ∀ i, u i = T.greedy k (q i) (s i) (v i) := by
  letI := T.eqU
  have move (i : Nat) (h : T.simulate k (Odd.pref s i) = (q i, v i)) :
      u i = T.greedy k (q i) (s i) (v i) := by
    rw [moves, resolver, h]
    exact T.choices.read_code _
  have sim (i : Nat) : T.simulate k (Odd.pref s i) = (q i, v i) := by
    induction i with
    | zero =>
      rw [tr.init, funext tr.zero]
      rfl
    | succ i ih =>
      rw [Odd.pref_succ, simulate, List.foldl_append]
      unfold simulate at ih
      rw [ih, List.foldl_cons, List.foldl_nil, tr.next, funext (tr.count i), move i ih]
  exact fun i => move i (sim i)

theorem correct (B : BWord X)
    (sound : ∀ b, ∃ k, ∀ s u q v p, T.Trace s u q v p →
      T.Checks s u q v k → MaxEven p → ¬ B.low s b)
    (resolve : ∀ k, ∃ b, ∀ s u q v p, T.Trace s u q v p →
      (∀ i, u i = T.greedy k (q i) (s i) (v i)) →
      ¬ B.low s b → T.Checks s u q v k ∧ MaxEven p) :
    T.toWord.equivalent B ∧ T.toWord.historyDeterministic := by
  have up (b : Nat) :
      ∃ k, ∀ s, B.low s b → ¬∃ w, T.toWord.high s w k := by
    obtain ⟨k, h⟩ := sound b
    refine ⟨k, ?_⟩
    rintro s low ⟨w, hw⟩
    obtain ⟨u, q, v, p, tr, _, good⟩ := T.decode s w
    obtain ⟨checks, even⟩ := (good k).mp hw
    exact h s u q v p tr checks even low
  have run (k : Nat) :
      ∃ b, ∀ s, ¬ B.low s b →
        T.toWord.high s (fun i => T.resolver k (Odd.pref s i) (s i)) k := by
    obtain ⟨b, h⟩ := resolve k
    refine ⟨b, fun s expensive => ?_⟩
    obtain ⟨u, q, v, p, tr, moves, good⟩ :=
      T.decode s (fun i => T.resolver k (Odd.pref s i) (s i))
    exact (good k).mpr (h s u q v p tr (T.follows tr moves) expensive)
  refine ⟨⟨up, ?_⟩, ?_⟩
  · intro k
    obtain ⟨b, h⟩ := run k
    exact ⟨b, fun s small => Classical.byContradiction fun expensive =>
      small ⟨_, h s expensive⟩⟩
  · intro k
    obtain ⟨b, h⟩ := run k
    obtain ⟨c, h'⟩ := up b
    exact ⟨c, T.resolver k, fun s large => h s (fun low => h' s low large)⟩

end Index.Sharp.Trans
