import Index.Enumeration
import Index.Factor

/-!
The two-bit greedy counters of §7, for arbitrary completed histories.
The two maxima may occur at different steps. A counter check survives
subsequent resets in the finite monitor through an absorbing failure.
-/
namespace Index.Factor.Greedy

structure Counter where
  count : Nat
  seenP : Bool
  seenE : Bool
deriving Repr, DecidableEq

def reset : Counter := ⟨0,false,false⟩

/-- The two arguments following the thresholds are the actual source
and target. The test on the count is made after the update. -/
def update (p e : Nat) (s : Counter) (a b : Nat) : Counter :=
  if a > p ∨ b > e then reset else
    let u := s.seenP || (a == p)
    let v := s.seenE || (b == e)
    if u && v then ⟨s.count+1,false,false⟩ else ⟨s.count,u,v⟩

variable {G : Game} (t : Tree G) (p e : Nat)

def step (s : Counter) (z : Step G) := update p e s (source t z) (target z)

def run (s : Counter) (w : History G) := w.foldl (step t p e) s

theorem append (s : Counter) (u v : History G) :
    run t p e s (u ++ v) = run t p e (run t p e s u) v := by
  simp [run,List.foldl_append]

/-- Every checked value, including any earlier value subsequently reset,
is bounded by h. -/
def bounded (h : Nat) (w : History G) :=
  ∀ u v, w = u ++ v → (run t p e reset u).count ≤ h

private def good (w : History G) :=
  attains (source t) w p ∧ attains target w e

private def small (w : History G) :=
  ∀ z ∈ w, source t z ≤ p ∧ target z ≤ e

private def witness (w : History G) (s : Counter) :=
  ∃ (l : History G) (bs : List (History G)) (v : History G),
    w = l ++ bs.flatten ++ v ∧ bs.length = s.count ∧
    (∀ a ∈ bs, good t p e a) ∧ small t p e v ∧
    (s.seenP = true ↔ ∃ z ∈ v, source t z = p) ∧
    (s.seenE = true ↔ ∃ z ∈ v, target z = e)

private theorem fresh (w : History G) : witness t p e w reset :=
  ⟨w,[],[],by simp [small,reset]⟩

private theorem extend {w : History G} {s : Counter}
    (h : witness t p e w s) (z : Step G) :
    witness t p e (w ++ [z]) (step t p e s z) := by
  unfold step update
  split
  · exact fresh t p e _
  rename_i low
  obtain ⟨l,bs,v,rfl,len,blocks,lt,src,tgt⟩ := h
  have sm : small t p e (v ++ [z]) := by
    intro x hx
    rcases List.mem_append.mp hx with mem|mem
    · exact lt x mem
    cases List.mem_singleton.mp mem
    omega
  have sp : (s.seenP || (source t z == p)) = true ↔
      ∃ x ∈ v ++ [z], source t x = p := by
    simp [src,or_and_right,exists_or]
  have te : (s.seenE || (target z == e)) = true ↔
      ∃ x ∈ v ++ [z], target x = e := by
    simp [tgt,or_and_right,exists_or]
  dsimp only
  split
  · rename_i both
    obtain ⟨u,v'⟩ := Bool.and_eq_true_iff.mp both
    have completed : good t p e (v ++ [z]) :=
      ⟨⟨sp.mp u,fun x m => (sm x m).1⟩,⟨te.mp v',fun x m => (sm x m).2⟩⟩
    refine ⟨l,bs ++ [v ++ [z]],[],by simp,by simp [len],?_,by simp [small]⟩
    intro b hb
    rcases List.mem_append.mp hb with mem|mem
    · exact blocks b mem
    cases List.mem_singleton.mp mem
    exact completed
  · exact ⟨l,bs,v ++ [z],by simp,len,blocks,sm,sp,te⟩

private theorem recorded (w : History G) :
    witness t p e w (run t p e reset w) := by
  suffices ∀ v : History G, witness t p e v.reverse (run t p e reset v.reverse) by
    simpa using this w.reverse
  intro v
  induction v with
  | nil => exact fresh t p e []
  | cons z v ih =>
    rw [List.reverse_cons,append]
    exact extend t p e ih z

/-- Between resets either an increment has occurred or all occurrences
in the scanned word are still visible. The latter case excludes seeing
both priorities on a nonempty interval. -/
private theorem scan (w : History G) (sm : small t p e w) (s : Counter) :
    let q := run t p e s w
    s.count < q.count ∨
      (s.count = q.count ∧
        (s.seenP = true ∨ (∃ z ∈ w, source t z = p) → q.seenP = true) ∧
        (s.seenE = true ∨ (∃ z ∈ w, target z = e) → q.seenE = true) ∧
        (w = [] ∨ ¬(q.seenP = true ∧ q.seenE = true))) := by
  induction w generalizing s with
  | nil => exact .inr ⟨rfl,by simp [run],by simp [run],.inl rfl⟩
  | cons z w ih =>
    let r := step t p e s z
    let q := run t p e r w
    have low := sm z (by simp)
    have info : s.count < r.count ∨
        (s.count = r.count ∧
          (s.seenP = true ∨ source t z = p → r.seenP = true) ∧
          (s.seenE = true ∨ target z = e → r.seenE = true) ∧
          ¬(r.seenP = true ∧ r.seenE = true)) := by
      unfold r step update
      rw [ite_eq_right (by omega : ¬(source t z > p ∨ target z > e))]
      dsimp only
      split
      · exact .inl (Nat.lt_succ_self _)
      · rename_i clear
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at clear ⊢
        exact .inr ⟨trivial,id,id,clear⟩
    have rest := ih (fun x hx => sm x (List.mem_cons_of_mem _ hx)) r
    change s.count < q.count ∨ (s.count = q.count ∧ _)
    rcases rest with inc|⟨eq,sp,te,last⟩
    · exact .inl (Nat.lt_of_le_of_lt
        (info.elim Nat.le_of_lt (fun h => Nat.le_of_eq h.1)) inc)
    rcases info with inc|⟨eq',src,tgt,clear⟩
    · exact .inl (Nat.lt_of_lt_of_eq inc eq)
    refine .inr ⟨eq'.trans eq,?_,?_,.inr ?_⟩
    · intro seen
      apply sp
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left] at seen
      exact seen.elim (fun h => .inl (src (.inl h)))
        (fun h => h.elim (fun hz => .inl (src (.inr hz))) Or.inr)
    · intro seen
      apply te
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left] at seen
      exact seen.elim (fun h => .inl (tgt (.inl h)))
        (fun h => h.elim (fun hz => .inl (tgt (.inr hz))) Or.inr)
    · rcases last with rfl|ok
      · exact clear
      · exact ok

private theorem increment {w : History G} (h : good t p e w) (s : Counter) :
    s.count < (run t p e s w).count := by
  have sm : small t p e w := fun z hz => ⟨h.1.2 z hz,h.2.2 z hz⟩
  rcases scan t p e w sm s with inc|⟨_,sp,te,last⟩
  · exact inc
  rcases last with rfl|no
  · obtain ⟨_,m,_⟩ := h.1.1
    contradiction
  · exact False.elim (no ⟨sp (.inr h.1.1),te (.inr h.2.1)⟩)

private theorem consecutive {bs : List (History G)}
    (blocks : ∀ a ∈ bs, good t p e a) (s : Counter) :
    s.count + bs.length ≤ (run t p e s bs.flatten).count := by
  induction bs generalizing s with
  | nil => exact Nat.le_refl _
  | cons w bs ih =>
    rw [List.flatten_cons,append,List.length_cons]
    have := increment t p e (blocks w (by simp)) s
    have := ih (fun a ha => blocks a (List.mem_cons_of_mem _ ha)) (run t p e s w)
    omega

/-- Exactness for one prescribed pair, without a parity assumption. -/
theorem bounded_iff (h : Nat) (w : History G) :
    bounded t p e h w ↔
      ∀ (l r : History G) (blocks : List (History G)), w = l ++ blocks.flatten ++ r →
        (∀ a ∈ blocks, attains (source t) a p ∧ attains target a e) →
          blocks.length ≤ h := by
  constructor
  · intro test l r bs eq ok
    have ub := test _ _ eq
    rw [append] at ub
    have lb := consecutive t p e (bs := bs) ok (run t p e reset l)
    omega
  · intro safe u v eq
    obtain ⟨l,bs,r,cut,len,ok,_⟩ := recorded t p e u
    rw [← len]
    exact safe l (r ++ v) bs (by simp [eq,cut]) ok

/-- Only indices from the actual finite palettes need be monitored.
The second index is an offset. Its parity is tested after adding lo. -/
theorem safe_iff (h : Nat) (w : History G) :
    Safe t h w ↔
      ∀ p : Fin G.colors, ∀ e : Fin (G.width+1),
        p.val % 2 = 1 → (G.lo+e.val) % 2 = 0 →
          bounded t p.val (G.lo+e.val) h w := by
  constructor
  · intro hs q i odd even
    apply (bounded_iff ..).mpr
    intro l r bs eq ok
    exact hs _ _ l r bs odd even eq ok
  · intro all q i l r bs odd even eq ok
    by_cases empty : bs = []
    · simp [empty]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil bs empty
    obtain ⟨⟨⟨x,_,hx⟩,_⟩,⟨⟨y,_,hy⟩,_⟩⟩ := ok a ha
    subst q i
    exact (bounded_iff ..).mp (all (G.source (t x.1.1) x.1.2 x.2.1.1)
      y.2.1.2 odd even) l r bs eq ok

/-! The instruction selector reads only the two bits and two priorities.
There is no need to test the count when choosing an instruction. -/

inductive Op where
  | clear
  | hold
  | incrementCheck
deriving Repr, DecidableEq

def Op.apply : Op → Nat → Nat
  | .clear, _ => 0
  | .hold, n => n
  | .incrementCheck, n => n+1

def control (u v : Bool) (a b : Nat) : Op × Bool × Bool :=
  if a > p ∨ b > e then (.clear,false,false) else
    let x := u || (a == p)
    let y := v || (b == e)
    if x && y then (.incrementCheck,false,false) else (.hold,x,y)

theorem control_spec (s : Counter) (a b : Nat) :
    let cmd := control p e s.seenP s.seenE a b
    update p e s a b = ⟨cmd.1.apply s.count,cmd.2.1,cmd.2.2⟩ := by
  simp only [control,update]
  split
  · rfl
  · split <;> rfl

def command (s : Counter) (z : Step G) :=
  (control p e s.seenP s.seenE (source t z) (target z)).1

private theorem next_count (s : Counter) (z : Step G) :
    (step t p e s z).count = (command t p e s z).apply s.count :=
  congrArg Counter.count (control_spec p e s (source t z) (target z))

/-- The check takes place only on an increment and uses the new value. -/
def checks (h : Nat) (w : History G) :=
  ∀ (u : History G) (z : Step G) (v : History G), w = u ++ z :: v →
    command t p e (run t p e reset u) z = .incrementCheck →
      (run t p e reset u).count + 1 ≤ h

theorem bounded_iff_checks (h : Nat) (w : History G) :
    bounded t p e h w ↔ checks t p e h w := by
  constructor
  · intro test u z v eq cmd
    have le := test (u ++ [z]) v (by simp [eq])
    rw [append] at le
    change (step t p e (run t p e reset u) z).count ≤ h at le
    rw [next_count,cmd] at le
    exact le
  · intro test u v eq
    suffices ∀ a r : History G, w = a.reverse ++ r →
        (run t p e reset a.reverse).count ≤ h by
      simpa using this u.reverse v (by simpa using eq)
    intro a
    induction a with
    | nil => exact fun _ _ => Nat.zero_le _
    | cons z a ih =>
      intro r cut
      rw [List.reverse_cons] at cut ⊢
      rw [append]
      change (step t p e (run t p e reset a.reverse) z).count ≤ h
      rw [next_count]
      have e' : w = a.reverse ++ z :: r := by simpa using cut
      cases cmd : command t p e (run t p e reset a.reverse) z with
      | clear => exact Nat.zero_le _
      | hold => exact ih _ e'
      | incrementCheck => exact test _ _ _ e' cmd

theorem safe_iff_checks (h : Nat) (w : History G) :
    Safe t h w ↔
      ∀ p : Fin G.colors, ∀ e : Fin (G.width+1),
        p.val % 2 = 1 → (G.lo+e.val) % 2 = 0 →
          checks t p.val (G.lo+e.val) h w := by
  simp only [safe_iff,bounded_iff_checks]

/-! Finite monitor at a specified cap. -/

/-- Failure is absorbing. Successful cells store only a bounded count
and the two bits. -/
abbrev Cell (h : Nat) := Option (Fin (h+1) × Bool × Bool)

variable (h : Nat)

def encode (s : Counter) : Cell h :=
  if ok : s.count ≤ h then
    some (⟨s.count,Nat.lt_succ_of_le ok⟩,s.seenP,s.seenE)
  else none

def tick (c : Cell h) (a b : Nat) : Cell h :=
  match c with
  | none => none
  | some (n,u,v) => encode h (update p e ⟨n.val,u,v⟩ a b)

def process (c : Cell h) (w : History G) :=
  w.foldl (fun c z => tick p e h c (source t z) (target z)) c

private theorem failed (w : History G) : process t p e h none w = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem checked (s : Counter) (w : History G) :
    (process t p e h (encode h s) w).isSome = true ↔
      ∀ u v, w = u ++ v → (run t p e s u).count ≤ h := by
  induction w generalizing s with
  | nil =>
    simp [process,encode,run,List.append_eq_nil_iff,eq_comm (a := ([] : History G))]
  | cons z w ih =>
    by_cases ok : s.count ≤ h
    · have eq : process t p e h (encode h s) (z::w) =
          process t p e h (encode h (step t p e s z)) w := by
        cases s with
        | mk n src tgt =>
          unfold process
          rw [List.foldl_cons,encode,dite_eq_left ok]
          rfl
      rw [eq,ih]
      constructor
      · intro all u v cut
        rcases List.cons_eq_append_iff.mp cut with ⟨rfl,_⟩|⟨a,rfl,eq'⟩
        · exact ok
        · exact all a v eq'
      · intro all u v cut
        exact all (z::u) v (by simp [cut])
    · have eq : encode h s = none := by simp [encode,ok]
      rw [eq,failed]
      exact ⟨fun no => by contradiction,
        fun all => False.elim (ok (all [] _ rfl))⟩

theorem process_iff (w : History G) :
    (process t p e h (encode h reset) w).isSome = true ↔ bounded t p e h w :=
  checked t p e h reset w

/-- Eager finite storage, one cell for each pair of indices. Unused
pairs are ignored by the final test. -/
abbrev Monitor (G : Game) (h : Nat) :=
  Vector (Vector (Cell h) (G.width+1)) G.colors

def initial (G : Game) (h : Nat) : Monitor G h :=
  Vector.ofFn fun _ => Vector.ofFn fun _ => encode h reset

def transition (m : Monitor G h) (a : Fin G.colors) (i : Fin (G.width+1)) :
    Monitor G h :=
  Vector.ofFn fun q => Vector.ofFn fun j =>
    tick q.val (G.lo+j.val) h m[q.val][j.val] a.val (G.lo+i.val)

def read (m : Monitor G h) (z : Step G) : Monitor G h :=
  transition h m (G.source (t z.1.1) z.1.2 z.2.1.1) z.2.1.2

def accepts (m : Monitor G h) : Bool :=
  (List.finRange G.colors).all fun q =>
    (List.finRange (G.width+1)).all fun j =>
      if q.val % 2 = 1 ∧ (G.lo+j.val) % 2 = 0 then m[q.val][j.val].isSome else true

def check (w : History G) : Bool :=
  accepts h (w.foldl (read t h) (initial G h))

theorem component (m : Monitor G h) (w : History G)
    (q : Fin G.colors) (j : Fin (G.width+1)) :
    (w.foldl (read t h) m)[q.val][j.val] =
      process t q.val (G.lo+j.val) h m[q.val][j.val] w := by
  induction w generalizing m with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons,ih]
    simp only [read,transition,Vector.getElem_ofFn]
    rfl

theorem check_iff (w : History G) : check t h w = true ↔ Safe t h w := by
  rw [safe_iff]
  unfold check accepts
  simp only [List.all_eq_true,List.mem_finRange,true_implies,component,initial,Vector.getElem_ofFn]
  constructor
  · intro test q j odd even
    have := test q j
    rw [ite_eq_left ⟨odd,even⟩] at this
    exact (process_iff ..).mp this
  · intro ok q j
    split
    · rename_i h
      exact (process_iff ..).mpr (ok q j h.1 h.2)
    · rfl

/-! A constructive size bound, independent of the tree and the history.
The enumeration is not needed to run the monitor. -/

private def cells (h : Nat) : List (Cell h) :=
  none :: (List.finRange (h+1)).flatMap (fun n =>
    [some (n,false,false), some (n,false,true), some (n,true,false), some (n,true,true)])

private theorem all_cells (x : Cell h) : x ∈ cells h := by
  cases x with
  | none => exact List.mem_cons_self
  | some x =>
    obtain ⟨n,u,v⟩ := x
    apply List.mem_cons.mpr
    right
    apply List.mem_flatMap.mpr
    exact ⟨n,List.mem_finRange _,by cases u <;> cases v <;> simp⟩

private theorem cells_length : (cells h).length = 4*(h+1)+1 := by
  simp [cells,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  omega

variable {α : Type}

open Index.Enumeration

private def arrays (xs : List α) (n : Nat) := (functions xs n).map Vector.ofFn

private theorem all_arrays {xs : List α} (all : ∀ x, x ∈ xs) {n : Nat}
    (v : Vector α n) : v ∈ arrays xs n := by
  apply List.mem_map.mpr
  refine ⟨fun i => v[i.val],all_functions all _,?_⟩
  apply Vector.ext
  intro i hi
  simp

private theorem arrays_length (xs : List α) (n : Nat) :
    (arrays xs n).length = xs.length ^ n := by
  rw [arrays,List.length_map]
  induction n with
  | zero => simp [functions]
  | succ n ih =>
    simp [functions,List.length_flatMap,List.map_const',List.sum_replicate_nat,ih,Nat.pow_succ]

def states (G : Game) (h : Nat) : List (Monitor G h) :=
  arrays (arrays (cells h) (G.width+1)) G.colors

theorem mem_states (m : Monitor G h) : m ∈ states G h :=
  all_arrays (all_arrays (all_cells h)) m

theorem states_length (G : Game) (h : Nat) :
    (states G h).length = (4*(h+1)+1) ^ (G.colors*(G.width+1)) := by
  rw [states,arrays_length,arrays_length,cells_length,Nat.mul_comm G.colors,Nat.pow_mul]

end Index.Factor.Greedy
