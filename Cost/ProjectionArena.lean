import Cost.ProjectionHard

namespace Cost.Projection
open Index Index.Round
open Cost

/-- Finite private controls, with a complete reply determined by its
direction, target name and counter operation. -/
structure Arena (L : Type) where
  Q : Type
  M : Type
  states : Listing Q
  moves : Listing M
  eqQ : DecidableEq Q
  eqM : DecidableEq M
  start : Q
  enabled : L → Q → M → Bool
  offered : L → Q → M → Bool × Q × Op → Bool

namespace Arena
variable {L : Type} (A : Arena L)

abbrev Reply := Bool × A.Q × Op
abbrev Pos := List Bool × A.Q
abbrev Vertex := A.Pos × Nat

def replies : Listing A.Reply := Listing.bool.prod (A.states.prod GameWord.opList)

def readReply (r : Fin ((A.replies).elems.length+1)) : A.Reply :=
  if h : r.val < (A.replies).elems.length then A.replies.read ⟨_,h⟩
  else (false,A.start,.skip)

theorem readReply_onto (r : A.Reply) : ∃ d, A.readReply d = r := by
  obtain ⟨j,hj⟩ := A.replies.onto r
  exact ⟨j.castSucc,by simpa [readReply,j.isLt] using hj⟩

def game (letters : Listing L) : Cost.Game where
  letters := letters.elems.length
  states := A.states.elems.length
  moves := A.moves.elems.length
  replies := A.replies.elems.length
  enabled l q u := A.enabled (letters.read l) (A.states.read q) (A.moves.read u)
  offered l q u r := A.offered (letters.read l) (A.states.read q) (A.moves.read u) (A.readReply r)
  edge _ _ _ r :=
    letI := A.eqQ
    let x := A.readReply r
    (x.1,A.states.code x.2.1,x.2.2)

variable (letters : Listing L) [DecidableEq L]

def tree (t : List Bool → L) : (A.game letters).Tree :=
  fun a => letters.code (t a)

def encodePos (p : A.Pos) : (A.game letters).Pos :=
  letI := A.eqQ
  (p.1,A.states.code p.2)

def decodePos (p : (A.game letters).Pos) : A.Pos := (p.1,A.states.read p.2)

def root : (A.game letters).Pos := A.encodePos letters ([],A.start)

omit [DecidableEq L] in
theorem pos_roundtrip (p : A.Pos) : A.decodePos letters (A.encodePos letters p) = p := by
  letI := A.eqQ
  exact Prod.ext rfl (A.states.read_code p.2)

def advance (v : A.Vertex) (r : A.Reply) : A.Vertex :=
  ((v.1.1 ++ [r.1],r.2.1),r.2.2.pack v.2)

def encodeV (v : A.Vertex) : (A.game letters).Vertex :=
  (A.encodePos letters v.1,v.2)

def decodeV (v : (A.game letters).Vertex) : A.Vertex :=
  (A.decodePos letters v.1,v.2)

theorem decode_advance (t : List Bool → L) (v : (A.game letters).Vertex)
    (u : (A.game letters).Move) (r : (A.game letters).Reply) :
    A.decodeV letters (Cost.Game.advance (A.tree letters t) v u r) =
      A.advance (A.decodeV letters v) (A.readReply r) := by
  letI := A.eqQ
  change ((v.1.1 ++ [(A.readReply r).1],A.states.read (A.states.code (A.readReply r).2.1)),
    (A.readReply r).2.2.pack v.2) = _
  rw [Listing.read_code]
  rfl

theorem encode_advance (t : List Bool → L) (v : A.Vertex) (u : (A.game letters).Move)
    (r : (A.game letters).Reply) :
    A.encodeV letters (A.advance v (A.readReply r)) =
      Cost.Game.advance (A.tree letters t) (A.encodeV letters v) u r := rfl

/-- Winning private plans in the typed interpreter. Keeping the
incoming reset bit in the packed charge makes compilation exact. -/
structure Plan (t : List Bool → L) (b : Nat) where
  S : Type
  pos : S → A.Vertex
  play : S → A.M
  update : S → A.Reply → S
  init : S
  start : pos init = (([],A.start),0)
  legal : ∀ s, (pos s).2 / 2 ≤ b ∧ A.enabled (t (pos s).1.1) (pos s).1.2 (play s) = true
  step : ∀ s r, A.offered (t (pos s).1.1) (pos s).1.2 (play s) r = true →
    pos (update s r) = A.advance (pos s) r
  fair : ∀ (s : Nat → S) (r : Nat → A.Reply),
    (∀ i, A.offered (t (pos (s i)).1.1) (pos (s i)).1.2 (play (s i)) (r i) = true) →
    (∀ i, s (i+1) = update (s i) (r i)) → MaxEven (fun i => (pos (s i)).2 % 2)

theorem wins_iff (t : List Bool → L) (b : Nat) :
    (A.game letters).Wins (A.tree letters t) b (A.root letters) ↔ Nonempty (A.Plan t b) := by
  classical
  constructor
  · rintro ⟨P,s,hs⟩
    have same (x : P.S) (r : (A.game letters).Reply) :
        Cost.Game.listed (A.tree letters t) (P.pos x).1 (P.play x) r =
          (A.offered (t (P.pos x).1.1) (A.states.read (P.pos x).1.2)
            (A.moves.read (P.play x)) (A.readReply r) = true) := by
      change (A.offered (letters.read (letters.code (t (P.pos x).1.1)))
        (A.states.read (P.pos x).1.2) (A.moves.read (P.play x)) (A.readReply r) = true) = _
      rw [Listing.read_code]
    let reply (r : A.Reply) := (A.readReply_onto r).choose
    have replyEq (r : A.Reply) : A.readReply (reply r) = r := (A.readReply_onto r).choose_spec
    refine ⟨{ S := P.S
              pos := fun x => A.decodeV letters (P.pos x)
              play := fun x => A.moves.read (P.play x)
              update := fun x r => P.update x (reply r)
              init := s
              start := ?_
              legal := ?_
              step := ?_
              fair := ?_ }⟩
    · have h := congrArg (A.decodeV letters) hs
      simpa only [root,decodeV,pos_roundtrip] using h
    · intro x
      have h := P.legal x
      change (P.pos x).2 / 2 ≤ b ∧
        A.enabled (letters.read (letters.code (t (P.pos x).1.1)))
          (A.states.read (P.pos x).1.2) (A.moves.read (P.play x)) = true at h
      change (P.pos x).2 / 2 ≤ b ∧ A.enabled (t (P.pos x).1.1)
        (A.states.read (P.pos x).1.2) (A.moves.read (P.play x)) = true
      simpa only [Listing.read_code] using h
    · intro x r offered
      have h : A.offered (t (P.pos x).1.1) (A.states.read (P.pos x).1.2)
          (A.moves.read (P.play x)) (A.readReply (reply r)) = true := by
        rw [replyEq]
        exact offered
      have step := congrArg (A.decodeV letters) (P.step x (reply r) (fun e => e (Eq.mpr (same x _) h)))
      exact step.trans ((A.decode_advance letters t _ _ _).trans (by rw [replyEq]))
    · intro f r offered updates
      refine P.inf f (fun i => reply (r i)) (fun i stop => stop ?_) updates false
      apply Eq.mpr (same (f i) _)
      rw [replyEq]
      exact offered i
  · rintro ⟨P⟩
    letI := A.eqQ
    letI := A.eqM
    let play (x : P.S) := A.moves.code (P.play x)
    have listed (x : P.S) (r : (A.game letters).Reply) :
        Cost.Game.listed (A.tree letters t) (A.encodeV letters (P.pos x)).1 (play x) r =
          (A.offered (t (P.pos x).1.1) (P.pos x).1.2 (P.play x) (A.readReply r) = true) := by
      unfold Cost.Game.listed tree game encodeV encodePos play
      simp only [Listing.read_code]
    refine ⟨{ S := P.S
              pos := fun x => A.encodeV letters (P.pos x)
              play := play
              update := fun x r => P.update x (A.readReply r)
              legal := ?_
              done := fun _ _ _ => trivial
              step := ?_
              inf := ?_ },P.init,?_⟩
    · intro x
      change (P.pos x).2 / 2 ≤ b ∧
        A.enabled (letters.read (letters.code (t (P.pos x).1.1)))
          (A.states.read (A.states.code (P.pos x).1.2)) (A.moves.read (A.moves.code (P.play x))) = true
      simpa only [Listing.read_code] using P.legal x
    · intro x r cont
      have h := Eq.mp (listed x r) (Classical.byContradiction cont)
      exact (congrArg (A.encodeV letters) (P.step x _ h)).trans (A.encode_advance letters t _ _ _)
    · intro f r cont updates _
      exact P.fair f (fun i => A.readReply (r i))
        (fun i => Eq.mp (listed (f i) (r i)) (Classical.byContradiction (cont i))) updates
    · change A.encodeV letters (P.pos P.init) = _
      rw [P.start]
      rfl

omit [DecidableEq L] in
/-- Realise a linear scan whose continuing reply advances one step.
The scan can end at an empty offer, or can continue with an eventual
suffix without resets. -/
theorem linear {t : List Bool → L} {b : Nat} (ok : Nat → Prop)
    (v : Nat → A.Vertex) (m : Nat → A.M)
    (init : v 0 = (([],A.start),0)) (available : ok 0)
    (legal : ∀ i, ok i → (v i).2 / 2 ≤ b ∧ A.enabled (t (v i).1.1) (v i).1.2 (m i) = true)
    (step : ∀ i r, ok i → A.offered (t (v i).1.1) (v i).1.2 (m i) r = true →
      ok (i+1) ∧ v (i+1) = A.advance (v i) r)
    (tail : ∃ n, (∀ i ≥ n, ¬ ok i) ∨ ∀ i ≥ n, (v i).2 % 2 = 0) :
    Nonempty (A.Plan t b) := by
  classical
  let S := {i : Nat // ok i}
  let update (i : S) (_ : A.Reply) : S := if h : ok (i.val+1) then ⟨i.val+1,h⟩ else ⟨0,available⟩
  have next (i : S) (r : A.Reply) (h : A.offered (t (v i.val).1.1) (v i.val).1.2 (m i.val) r = true) :
      (update i r).val = i.val+1 := by
    unfold update
    rw [dite_eq_left (step i.val r i.property h).1]
  refine ⟨{ S := S
            pos := fun i => v i.val
            play := fun i => m i.val
            update := update
            init := ⟨0,available⟩
            start := init
            legal := fun i => legal i.val i.property
            step := ?_
            fair := ?_ }⟩
  · intro i r h
    change v (update i r).val = _
    rw [next i r h]
    exact (step i.val r i.property h).2
  · intro f r offered updates
    have grow (i : Nat) : (f (i+1)).val = (f i).val+1 :=
      (congrArg Subtype.val (updates i)).trans (next (f i) (r i) (offered i))
    have large (i : Nat) : i ≤ (f i).val := by
      induction i with
      | zero => omega
      | succ i ih => rw [grow]; omega
    obtain ⟨n,h | h⟩ := tail
    · exact False.elim (h _ (large n) (f n).property)
    · refine ⟨0,rfl,?_,n,?_⟩
      · intro j
        exact ⟨max n j,Nat.le_max_right ..,h _ (Nat.le_trans (Nat.le_max_left ..) (large _))⟩
      · intro i hi
        exact Nat.le_of_eq (h _ (Nat.le_trans hi (large _)))

omit [DecidableEq L] in
/-- Follow prescribed replies through an arbitrary private plan.
The argument only uses that each reply is offered by the actual move. -/
theorem Plan.follow {t : List Bool → L} {b : Nat} (P : A.Plan t b)
    (v : Nat → A.Vertex) (r : Nat → A.Reply) {x : P.S} (init : P.pos x = v 0)
    {n : Nat}
    (keep : ∀ i < n, v (i+1) = A.advance (v i) (r i))
    (offer : ∀ i < n, ∀ m, A.enabled (t (v i).1.1) (v i).1.2 m = true →
      A.offered (t (v i).1.1) (v i).1.2 m (r i) = true) :
    ∃ x : P.S, P.pos x = v n := by
  let path : Nat → P.S := Nat.rec x (fun i s => P.update s (r i))
  refine ⟨path n,?_⟩
  have same (i) (hi : i ≤ n) : P.pos (path i) = v i := by
    induction i with
    | zero => exact init
    | succ i ih =>
      have iv := ih (by omega)
      have enabled := (P.legal (path i)).2
      rw [iv] at enabled
      have move := offer i (by omega) _ enabled
      rw [← iv] at move
      change P.pos (P.update (path i) (r i)) = v (i+1)
      rw [P.step _ _ move,iv,keep i (by omega)]
  exact same n (Nat.le_refl _)

omit [DecidableEq L] in
theorem Plan.follow_infinite {t : List Bool → L} {b : Nat} (P : A.Plan t b)
    (v : Nat → A.Vertex) (r : Nat → A.Reply) {x : P.S} (init : P.pos x = v 0)
    (keep : ∀ i, v (i+1) = A.advance (v i) (r i))
    (offer : ∀ i m, A.enabled (t (v i).1.1) (v i).1.2 m = true →
      A.offered (t (v i).1.1) (v i).1.2 m (r i) = true) :
    MaxEven (fun i => (v i).2 % 2) := by
  let path : Nat → P.S := Nat.rec x (fun i s => P.update s (r i))
  have same (i) : P.pos (path i) = v i := by
    induction i with
    | zero => exact init
    | succ i ih =>
      have enabled := (P.legal (path i)).2
      rw [ih] at enabled
      have move := offer i _ enabled
      rw [← ih] at move
      change P.pos (P.update (path i) (r i)) = v (i+1)
      rw [P.step _ _ move,ih,keep i]
  have legal (i) : A.offered (t (P.pos (path i)).1.1) (P.pos (path i)).1.2
      (P.play (path i)) (r i) = true := by
    rw [same]
    exact offer i _ (by rw [← same]; exact (P.legal (path i)).2)
  have fair := P.fair path r legal (fun _ => rfl)
  simpa only [same] using fair

end Arena
end Cost.Projection
