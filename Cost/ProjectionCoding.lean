import Cost.ProjectionCode

namespace Cost.Projection.Code
open Index Index.Factor Index.Sharp
variable {w l letters : Nat}

abbrev GuessBuffer (w : Nat) := Fin (w+1) → Option (Decoration w)
abbrev DirBuffer (w : Nat) := Fin (w+1) → Bool

def check (past : GuessBuffer w) (dirs : DirBuffer w) (bit : Bool) : Bool :=
  match past (Fin.last w) with
  | none => true
  | some guess =>
    letI : DecidableEq (DirBuffer w) := (Listing.fin _).decFunc
    !(B.test _ (.fin _) (fun j => decide (dirs = code j) && (guess j != bit)))

theorem check_iff {past : GuessBuffer w} {dirs : DirBuffer w} {bit : Bool} :
    check past dirs bit = true ↔
      ∀ guess, past (Fin.last w) = some guess → ∀ j, dirs = code j → guess j = bit := by
  cases h : past (Fin.last w)
  · simp [check,h]
  · simp [check,h,B.test,Listing.fin,not_and]

def pairLetters (l : Nat) := (Listing.fin l).prod Listing.bool

def paired (t : InputTree l) (X : Address → Bool) : InputTree (pairLetters l).elems.length :=
  fun a => (pairLetters l).code (t a,X a)

def joint (label : Fin l → Decoration w → Fin letters)
    (t : InputTree l) (D : Address → Decoration w) : InputTree letters :=
  fun a => label (t a) (D a)

variable (S : STree letters) (label : Fin l → Decoration w → Fin letters)

abbrev GuessMove := Decoration w × S.M

/-- Check each guessed bit at its assigned descendant while running
the original S machine on the guesses. The checks use finite control only. -/
def oneSet : STree (pairLetters l).elems.length :=
  letI : DecidableEq S.Q := S.stateEq
  letI : DecidableEq (Decoration w) := (Listing.fin _).decFunc
  letI : DecidableEq (GuessBuffer w) := (Listing.fin _).decFunc
  letI : DecidableEq (DirBuffer w) := (Listing.fin _).decFunc
  { Q := S.Q × GuessBuffer w × DirBuffer w
    M := GuessMove (w := w) S
    C := S.C
    states := S.states.prod
      ((Listing.arr (w+1) (Listing.arr w Listing.bool).option).prod (Listing.arr _ .bool))
    moves := (Listing.arr w .bool).prod S.moves
    counters := S.counters
    stateEq := inferInstance
    start := (S.start,fun _ => none,fun _ => false)
    legal := fun (q,past,dirs) x (guess,m) d =>
      let a := (pairLetters l).read x
      check past dirs a.2 && S.legal q (label a.1 guess) m d
    next := fun (q,past,dirs) x (guess,m) d =>
      let a := (pairLetters l).read x
      (S.next q (label a.1 guess) m d,push (some guess) past,push d dirs)
    priority := fun q x m d => S.priority q.1 (label ((pairLetters l).read x).1 m.1) m.2 d
    action := fun q x m d c => S.action q.1 (label ((pairLetters l).read x).1 m.1) m.2 d c }

theorem oneSet_priorities
    (bounds : ∀ q x m d, let p := S.priority q x m d; p = 1 ∨ p = 2)
    (q : (oneSet S label).Q) (x : Fin (pairLetters l).elems.length)
    (m : (oneSet S label).M) (d : Bool) :
    let p := (oneSet S label).priority q x m d
    p = 1 ∨ p = 2 := bounds q.1 (label ((pairLetters l).read x).1 m.1) m.2 d

variable {S label}
variable (t : InputTree l) (X : Address → Bool)
variable (ρ : Address → GuessMove (w := w) S) (δ : Nat → Bool)

def priorGuesses (n : Nat) : GuessBuffer w :=
  older (fun i => some (ρ (Odd.pref δ i)).1) none n

def priorDirections (n : Nat) : DirBuffer w := older δ false n

private theorem read_paired (a : Address) :
    (pairLetters l).read (paired t X a) = (t a,X a) := Listing.read_code _ _

theorem states_along (n : Nat) :
    (oneSet S label).rayState (paired t X) ρ δ n =
      (S.rayState (joint label t (fun a => (ρ a).1)) (fun a => (ρ a).2) δ n,
        priorGuesses ρ δ n,priorDirections (w := w) δ n) := by
  induction n with
  | zero =>
    apply Prod.ext rfl
    apply Prod.ext
    · funext i
      change none = older (fun n => some (ρ (Odd.pref δ n)).1) none 0 i
      simp [older]
    · funext i
      change false = older δ false 0 i
      simp [older]
  | succ n ih =>
    rw [STree.rayState.eq_def]
    change (oneSet S label).next ((oneSet S label).rayState (paired t X) ρ δ n)
      (paired t X (Odd.pref δ n)) (ρ (Odd.pref δ n)) (δ n) = _
    rw [ih]
    dsimp only [oneSet]
    rw [read_paired,STree.rayState.eq_def]
    exact Prod.ext rfl (Prod.ext (older_step _ _ _) (older_step _ _ _))

theorem ray_iff (k : Nat) :
    (oneSet S label).rayHigh (paired t X) ρ δ k ↔
      (∀ i, check (priorGuesses ρ δ i) (priorDirections δ i) (X (Odd.pref δ i)) = true) ∧
      S.rayHigh (joint label t (fun a => (ρ a).1)) (fun a => (ρ a).2) δ k := by
  unfold STree.rayHigh
  rw [funext (states_along t X ρ δ)]
  simp only [oneSet,read_paired,Bool.and_eq_true,joint]
  constructor
  · rintro ⟨leg,par,count⟩
    exact ⟨fun i => (leg i).1,fun i => (leg i).2,par,count⟩
  · rintro ⟨codes,leg,par,count⟩
    exact ⟨fun i => ⟨codes i,leg i⟩,par,count⟩

theorem checked_guesses
    (checked : ∀ δ i, check (priorGuesses ρ δ i) (priorDirections δ i) (X (Odd.pref δ i)) = true) :
    (fun a => (ρ a).1) = decode X := by
  funext a j
  obtain ⟨δ,addr⟩ := address_ray (a ++ suffix j)
  let n := a.length+(w+1)
  have cut : Odd.pref δ n = a ++ suffix j := by simpa [n] using addr
  have ancestor : Odd.pref δ a.length = a := by
    have h := pref_take δ (show a.length ≤ n by dsimp [n]; omega)
    rw [cut] at h
    simpa using h.symm
  have dirs : priorDirections δ n = code j :=
    (suffix_path δ a.length j).mp (by rwa [ancestor])
  have guess : priorGuesses ρ δ n (Fin.last w) = some (ρ a).1 := by
    have h : w < n := by dsimp [n]; omega
    unfold priorGuesses older
    simp only [Fin.val_last]
    rw [ite_eq_left h,show n-(w+1) = a.length by dsimp [n]; omega,ancestor]
  have agrees := check_iff.mp (checked δ n) _ guess j dirs
  rw [cut] at agrees
  exact agrees

theorem true_guesses (moves : Address → S.M) (i : Nat) :
    check (priorGuesses (fun a => (decode (w := w) X a,moves a)) δ i)
      (priorDirections δ i) (X (Odd.pref δ i)) = true := by
  apply check_iff.mpr
  intro guess h j codeEq
  by_cases old : w < i
  · let base := i-(w+1)
    have eq : i = base+(w+1) := by dsimp [base]; omega
    unfold priorGuesses older at h
    simp only [Fin.val_last] at h
    rw [ite_eq_left old] at h
    have g := Option.some.inj h
    have cut : Odd.pref δ i = Odd.pref δ base ++ suffix j := by
      rw [eq]
      apply (suffix_path δ base j).mpr
      exact eq ▸ codeEq
    rw [← g,cut]
    rfl
  · unfold priorGuesses older at h
    simp [old] at h

/-- The suffix coding preserves the score on every bit labelling.
Correct guesses extend every original run and every compiled run
uses the actual decoded decoration at every address. -/
theorem oneSet_high (k : Nat) :
    (oneSet S label).high (paired t X) k ↔
      S.high (joint label t (decode X)) k := by
  constructor
  · rintro ⟨ρ,run⟩
    have check := checked_guesses X ρ (fun δ i => ((ray_iff t X ρ δ k).mp (run δ)).1 i)
    exact ⟨fun a => (ρ a).2,fun δ => by
      have score := ((ray_iff t X ρ δ k).mp (run δ)).2
      rwa [check] at score⟩
  · rintro ⟨moves,run⟩
    refine ⟨fun a => (decode X a,moves a),fun δ => (ray_iff t X _ δ k).mpr ⟨?_,run δ⟩⟩
    exact true_guesses X δ moves

end Cost.Projection.Code
