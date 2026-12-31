import Cost.MachineExecutable
import Cost.MachineVerifierMain
import Cost.ProjectionArena

/-! Running the instruction check together with the private game.
On any turn the opponent may switch permanently to checking either
child, with a skip and with no private control left. Enabledness at
the current node always includes the local instruction check. -/
namespace Cost.Machine.Shape.Instruction
open Index Row Row.Binary Projection

abbrev LetterPair (α : Type) := Symbol α × Ink
abbrev Control (α : Type) := State α × Option (Fin Row.Binary.states.elems.length)
abbrev Response (α : Type) := Bool × Control α × Op

variable {α : Type} [DecidableEq α]

def inspect (l : LetterPair α) (q : Control α) (d : Bool) : Response α :=
  (d,(next q.1 l.1 l.2 d,none),.skip)

def resume (l : LetterPair α) (q : Control α) (_s : Fin game.states) (_m : game.Move)
    (d : game.Reply) : Response α :=
  let e := out d
  (e.1,(next q.1 l.1 l.2 e.1,some (enc Row.Binary.states e.2.1)),e.2.2)

def Active (q : Control α) := q.2 ≠ none

def privateState (q : Control α) := q.2.getD start.2

def Offers (l : LetterPair α) (q : Control α) (m : game.Move) (r : Response α) :=
  r = inspect l q r.1 ∨ Active q ∧ ∃ d : game.Reply,
    game.offered (enc letters l.2.2) (privateState q) m d = true ∧
    r = resume l q (privateState q) m d

variable (ls : Listing α)

def ordinaryOffer (l : LetterPair α) (q : Control α) (m : game.Move) (r : Response α) :=
  decide (r = inspect l q r.1) ||
    (decide (q.2 ≠ none) && (List.finRange (tokens.elems.length+1)).any (fun d =>
      listed l.2.2 (privateState q) m d && decide (r = resume l q (privateState q) m d)))

def ordinaryArena : Arena (LetterPair α) where
  Q := Control α
  M := Fin Listing.bool.elems.length
  states := (states ls).prod (Listing.fin Row.Binary.states.elems.length).option
  moves := Listing.fin Listing.bool.elems.length
  eqQ := inferInstance
  eqM := inferInstance
  start := (init,some start.2)
  enabled l q _ := check q.1 l.1 l.2
  offered := ordinaryOffer

theorem offered (l : LetterPair α) (q : Control α) (m : game.Move) (r : Response α) :
    (ordinaryArena ls).offered l q m r = true ↔ Offers l q m r := by
  change ordinaryOffer l q m r = true ↔ _
  simp [ordinaryOffer,Offers,Active]
  exact or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun d =>
    and_congr (listed_iff _ _ _ d) Iff.rfl))

def both (t : Full α) (D : Address → Ink) (u : Address) : LetterPair α := (t u,D u)

def privateTree (D : Address → Ink) := code (fun u => (D u).2)

def project (v : (ordinaryArena ls).Vertex) : game.Vertex :=
  ((v.1.1,privateState v.1.2),v.2)

theorem resume_step (t : Full α) (D : Address → Ink) (v : (ordinaryArena ls).Vertex)
    (m : game.Move) (d : game.Reply) :
    let r := resume (both t D v.1.1) v.1.2 (privateState v.1.2) m d
    Active r.2.1 ∧ project ls ((ordinaryArena ls).advance v r) =
      Game.advance (privateTree D) (project ls v) m d :=
  ⟨by intro h; contradiction,rfl⟩

variable {ls} {t : Full α} {D : Address → Ink} {b : Nat}

theorem plan_accepts (P : (ordinaryArena ls).Plan (both t D) b) : Accepts t D := by
  have visit (u : Address) : ∃ s, (P.pos s).1.1 = u ∧ (P.pos s).1.2.1 = state t D u := by
    induction u using snoc_induction with
    | root => exact ⟨P.init,by rw [P.start],by rw [P.start]; rfl⟩
    | child u d ih =>
      obtain ⟨s,atU,q⟩ := ih
      let r := inspect (both t D (P.pos s).1.1) (P.pos s).1.2 d
      have step := P.step s r ((offered ls ..).mpr (.inl rfl))
      refine ⟨P.update s r,?_,?_⟩
      · rw [step]; exact congrArg (· ++ [d]) atU
      · rw [step,state_child]
        change next (P.pos s).1.2.1 (t (P.pos s).1.1) (D (P.pos s).1.1) d = _
        rw [atU,q]
  intro u
  obtain ⟨s,atU,q⟩ := visit u
  rw [← atU] at q ⊢
  rw [← q]
  exact (P.legal s).2

theorem plan_wins (P : (ordinaryArena ls).Plan (both t D) b) :
    Game.Wins (privateTree D) b start := by
  classical
  let hold (x : P.S) := Active (P.pos x).1.2
  have initial : hold P.init := by
    unfold hold
    rw [P.start]
    intro h; contradiction
  let keep (x : P.S) := if hold x then x else P.init
  have stays (x : P.S) : hold (keep x) := by
    unfold keep
    split
    · assumption
    · exact initial
  let v (x : P.S) := P.pos (keep x)
  let m (x : P.S) := P.play (keep x)
  let r (x : P.S) (d : game.Reply) :=
    resume (both t D (v x).1.1) (v x).1.2 (privateState (v x).1.2) (m x) d
  let update (x : P.S) (d : game.Reply) := P.update (keep x) (r x d)
  let cont (x : P.S) (d : game.Reply) :=
    ¬ (Game.exits (privateTree D) b).stop (project ls (v x)) (m x) d
  have offer (x d) (go : cont x d) :
      (ordinaryArena ls).offered (both t D (v x).1.1) (v x).1.2 (m x) (r x d) = true :=
    (offered ls ..).mpr (.inr ⟨stays x,d,Classical.byContradiction go,rfl⟩)
  have active (x d) (go : cont x d) : keep (update x d) = update x d := by
    apply ite_eq_left
    unfold hold update
    rw [P.step _ _ (offer x d go)]
    exact (resume_step ls t D (v x) (m x) d).1
  refine ⟨{ S := P.S
            pos := fun x => project ls (v x)
            play := m
            update := update
            legal := fun x => ⟨(P.legal (keep x)).1,rfl⟩
            done := fun _ _ _ => trivial
            step := ?_
            inf := ?_ }, P.init,?_⟩
  · intro x d go
    change project ls (P.pos (keep (update x d))) = _
    rw [active x d go]
    unfold update
    rw [P.step _ _ (offer x d go)]
    exact (resume_step ls t D (v x) (m x) d).2
  · intro f d go eq _
    apply P.fair (fun i => keep (f i)) (fun i => r (f i) (d i))
      (fun i => offer _ _ (go i))
    intro i
    rw [eq i]
    exact active _ _ (go i)
  · change project ls (P.pos (keep P.init)) = _
    rw [show keep P.init = P.init from ite_eq_left initial,P.start]
    rfl

end Cost.Machine.Shape.Instruction
