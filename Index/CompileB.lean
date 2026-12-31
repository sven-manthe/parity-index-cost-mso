import Index.CostMachines

/-! Compile any finite pair emitter to a B-parity word machine.
Counters are write-only. The finite control stores just the two
flags per counter from the greedy construction. -/
namespace Index.Emitter
open Factor

variable {X : Type} {G : Game} (E : Emitter X)
abbrev Key (G : Game) := Fin G.colors × Fin (G.width+1)
abbrev Flags (G : Game) := Fin G.colors → Fin (G.width+1) → Bool × Bool

def emptyFlags (G : Game) : Flags G := fun _ _ => (false,false)

def cmd (c : Key G) (f : Bool × Bool) (x : Option (Nat × Nat)) :
    BOp × Bool × Bool :=
  match x with
  | none => (.hold,f)
  | some (a,b) => Greedy.control c.1.val (G.lo+c.2.val) f.1 f.2 a b

def advance (f : Flags G) (x : Option (Nat × Nat)) : Flags G :=
  fun p e => (cmd (p,e) (f p e) x).2

def relevant (c : Key G) := c.1.val % 2 = 1 ∧ (G.lo+c.2.val)%2 = 0

instance (c : Key G) : Decidable (relevant c) := by unfold relevant; infer_instance

def op (c : Key G) (f : Flags G) (x : Option (Nat × Nat)) : BOp :=
  if relevant c then (cmd c (f c.1 c.2) x).1 else .hold

def matchesFlags (f g : Flags G) := decide (∀ p e, f p e = g p e)

@[simp] theorem match_iff (f g : Flags G) : matchesFlags f g = true ↔ f = g := by
  simp only [matchesFlags,decide_eq_true_eq]
  exact ⟨fun h => funext (fun p => funext (h p)),by rintro rfl; intros; rfl⟩

def compile (G : Game) : BWord X where
  Q := E.Q × Flags G
  C := Key G
  states := E.states.prod (.arr _ (.arr _ (.prod .bool .bool)))
  counters := .prod (.fin _) (.fin _)
  initial z := E.initial z.1 && matchesFlags z.2 (emptyFlags G)
  legal z a y := E.legal z.1 a y.1 && matchesFlags y.2 (advance z.2 (E.output z.1 a y.1))
  priority z a y := E.priority z.1 a y.1
  action z a y c := op c z.2 (E.output z.1 a y.1)

variable (s : Nat → X) (q : Nat → E.Q)
def emitAt (i : Nat) := E.output (q i) (s i) (q (i+1))

theorem trace_succ (n : Nat) :
    E.trace s q (n+1) = E.trace s q n ++ (E.emitAt s q n).toList := by
  rw [trace,List.range_succ,List.filterMap_append]
  unfold trace emitAt
  simp only [List.filterMap_cons,List.filterMap_nil]
  cases E.output (q n) (s n) (q (n+1)) <;> rfl

def counter (c : Key G) (w : List (Nat × Nat)) :=
  w.foldl (fun u z => Greedy.update c.1.val (G.lo+c.2.val) u z.1 z.2) Greedy.reset

def current (c : Key G) (n : Nat) := counter c (E.trace s q n)

def flags (G : Game) (n : Nat) : Flags G :=
  fun p e => let a := E.current s q (p,e) n
             (a.seenP,a.seenE)

theorem one (c : Key G) (n : Nat) :
    let a := E.current s q c n
    let cmd := cmd c (a.seenP,a.seenE) (E.emitAt s q n)
    E.current s q c (n+1) = ⟨cmd.1.apply a.count,cmd.2.1,cmd.2.2⟩ := by
  dsimp only [current,counter]
  rw [trace_succ,List.foldl_append]
  cases E.emitAt s q n with
  | none => rfl
  | some z => exact Greedy.control_spec _ _ _ _ _

theorem flags_step (G : Game) (n : Nat) :
    E.flags s q G (n+1) = advance (E.flags s q G n) (E.emitAt s q n) := by
  funext p e
  unfold flags
  rw [E.one s q (G := G) (p,e) n]
  rfl

theorem values (c : Key G) (n : Nat) :
    bCount (fun i => op c (E.flags s q G i) (E.emitAt s q i)) n =
    if relevant c then (E.current s q c n).count else 0 := by
  induction n with
  | zero =>
    split <;> rfl
  | succ n ih =>
    rw [bCount,ih,op,E.one s q c n]
    by_cases h : relevant c
    · simp only [ite_eq_left h]; rfl
    · simp only [ite_eq_right h]; rfl

theorem earlier (n : Nat) (u v : List (Nat × Nat)) (eq : E.trace s q n = u ++ v) :
    ∃ r, E.trace s q r = u := by
  induction n generalizing v with
  | zero =>
    have : [] = u ++ v := eq
    exact ⟨0,by simp at this; exact this.1.symm⟩
  | succ n ih =>
    by_cases hv : v = []
    · exact ⟨n+1,by simpa [hv] using eq⟩
    rw [E.trace_succ] at eq
    cases he : E.emitAt s q n with
    | none => exact ih v (by simpa [he] using eq)
    | some z =>
      have last : ∃ v' a, v = v' ++ [a] := by
        cases rev : v.reverse with
        | nil => simp at rev; contradiction
        | cons a xs => exact ⟨xs.reverse,a,by simpa using congrArg List.reverse rev⟩
      obtain ⟨v',a,rfl⟩ := last
      rw [he] at eq
      rw [← List.append_assoc] at eq
      exact ih _ (List.append_inj' eq rfl).1

theorem all_counts (G : Game) (h : Nat) :
    (∀ c : Key G, ∀ n, bCount (fun i => op c (E.flags s q G i) (E.emitAt s q i)) n ≤ h) ↔
    ∀ n, Word.low G h (E.trace s q n) := by
  constructor
  · intro test n p e hp he u v eq
    obtain ⟨r,rfl⟩ := E.earlier s q n u v eq
    have le := test (p,e) r
    rw [E.values,ite_eq_left (show relevant (G := G) (p,e) from ⟨hp,he⟩)] at le
    exact le
  · intro low c n
    rw [E.values]
    split
    next rel => exact low n c.1 c.2 rel.1 rel.2 _ [] (List.append_nil _).symm
    exact Nat.zero_le _

theorem compile_iff (G : Game) (h : Nat) : (E.compile G).low s h ↔ E.cap G s h := by
  unfold BWord.low
  simp only [compile,Bool.and_eq_true,match_iff]
  constructor
  · rintro ⟨r,⟨init,reset⟩,next,par,counts⟩
    let x := fun i => (r i).1
    have fixed (i : Nat) : (r i).2 = E.flags s x G i := by
      induction i with
      | zero => exact reset
      | succ i ih => rw [(next i).2,ih,flags_step]; rfl
    refine ⟨x,⟨init,fun i => (next i).1⟩,par,(E.all_counts s x G h).mp ?_⟩
    simp only [fixed] at counts
    exact counts
  · rintro ⟨x,⟨init,next⟩,par,low⟩
    exact ⟨fun i => (x i,E.flags s x G i),⟨init,rfl⟩,
      fun i => ⟨next i,E.flags_step s x G i⟩,par,(E.all_counts s x G h).mpr low⟩
end Index.Emitter
