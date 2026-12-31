import Cost.MachineVerifierArenaCore

/-! A private winning plan lifts to the verifier arena whenever all
local checks pass. The checker branch keeps the current charge,
including the value earned immediately before the switch. -/
namespace Cost.Machine.Shape.Instruction
open Index Row Row.Binary Projection

variable {α : Type} [DecidableEq α]

def Simulates (l : LetterPair α) (q : Control α) (m : game.Move)
    (r : Response α) (d : game.Reply) :=
  game.offered (enc letters l.2.2) (privateState q) m d = true ∧ r = resume l q (privateState q) m d

open Classical in
noncomputable def recover (l : LetterPair α) (q : Control α) (m : game.Move)
    (r : Response α) : game.Reply :=
  if h : ∃ d, Simulates l q m r d then h.choose else 0

theorem recover_spec {l : LetterPair α} {q : Control α} {m : game.Move} {r : Response α}
    (offer : Offers l q m r) (active : Active r.2.1) :
    Active q ∧ Simulates l q m r (recover l q m r) := by
  rcases offer with eq | ⟨yes,hit⟩
  · have := congrArg (fun z : Response α => z.2.1.2) eq
    exact False.elim (active this)
  · have ex : ∃ d, Simulates l q m r d := hit
    unfold recover
    rw [dite_eq_left ex]
    exact ⟨yes,ex.choose_spec⟩

theorem inspection {l : LetterPair α} {q : Control α} {m : game.Move} {r : Response α}
    (offer : Offers l q m r) (done : ¬ Active r.2.1) :
    r = inspect l q r.1 := by
  rcases offer with eq | ⟨_,d,_,rfl⟩
  · exact eq
  · exact False.elim (done (by intro h; contradiction))

variable (ls : Listing α) (t : Full α) (D : Address → Ink) (b : Nat)

theorem lift_plan (ok : Accepts t D) (win : Game.Wins (privateTree D) b start) :
    Nonempty ((ordinaryArena ls).Plan (both t D) b) := by
  classical
  obtain ⟨P,x₀,h₀⟩ := win
  let S := Sum P.S (Address × Fin (b+1))
  let v : S → (ordinaryArena ls).Vertex
    | .inl x => (((P.pos x).1.1,(state t D (P.pos x).1.1,some (P.pos x).1.2)),(P.pos x).2)
    | .inr (u,c) => ((u,(state t D u,none)),2*c.val)
  let m : S → game.Move
    | .inl x => P.play x
    | .inr _ => move false
  let input (s : S) := both t D (v s).1.1
  let ctrl (s : S) : Control α := (v s).1.2
  have cap (s : S) : (v s).2 / 2 ≤ b := by
    cases s with
    | inl x => exact (P.legal x).1
    | inr u => simp [v]; exact Nat.le_of_lt_succ u.2.isLt
  have st (s : S) : (ctrl s).1 = state t D (v s).1.1 := by cases s <;> rfl
  let scan (s : S) (r : Response α) : S :=
    .inr ((v s).1.1 ++ [r.1],⟨(v s).2 / 2,Nat.lt_succ_of_le (cap s)⟩)
  let token (s : S) (r : Response α) := recover (input s) (ctrl s) (m s) r
  let update (s : S) (r : Response α) : S :=
    if Active r.2.1 then
      match s with
      | .inl x => .inl (P.update x (token s r))
      | .inr _ => scan s r
    else scan s r
  let good (s : S) (r : Response α) := Offers (input s) (ctrl s) (m s) r
  have play_step (x : P.S) (r : Response α) (off : good (.inl x) r) (go : Active r.2.1) :
      Game.listed (privateTree D) (P.pos x).1 (P.play x) (token (.inl x) r) ∧
      r = resume (input (.inl x)) (ctrl (.inl x)) (P.pos x).1.2 (P.play x) (token (.inl x) r) :=
    (recover_spec off go).2
  have play_go (x : P.S) (r : Response α) (go : Active r.2.1) :
      update (.inl x) r = .inl (P.update x (token (.inl x) r)) := by
    unfold update
    rw [ite_eq_left go]
  refine ⟨{ S := S
            pos := v
            play := m
            update := update
            init := .inl x₀
            start := ?_
            legal := ?_
            step := ?_
            fair := ?_ }⟩
  · simp only [v,h₀]; rfl
  · intro s
    refine ⟨cap s,?_⟩
    change check (ctrl s).1 (t (v s).1.1) (D (v s).1.1) = true
    rw [st]
    exact ok _
  · intro s r h
    have off : good s r := (offered ls ..).mp h
    by_cases active : Active r.2.1
    · have act : Active (ctrl s) := (recover_spec off active).1
      cases s with
      | inr y => exact False.elim (act rfl)
      | inl x =>
        obtain ⟨listed,eq⟩ := play_step x r off active
        have step := P.step x (token (.inl x) r) (fun nope => nope listed)
        rw [play_go x r active]
        conv => rhs; rw [eq]
        simp only [v,step,ctrl,input,Game.board,Game.advance,Game.dest,Game.op,privateTree,code,
          Arena.advance,resume,both,state_child]
        rfl
    · have eq := inspection off active
      unfold update
      rw [ite_eq_right active]
      conv => rhs; rw [eq]
      simp only [scan,v,st,Arena.advance,inspect,input,both,state_child,Op.pack,Op.act]
      rfl
  · intro f r offers steps
    have off (i) : good (f i) (r i) := (offered ls ..).mp (offers i)
    by_cases switched : ∃ n y, f n = .inr y
    · obtain ⟨n,y,eq⟩ := switched
      have later (i) (hi : n ≤ i) : ∃ z, f i = .inr z := by
        induction i with
        | zero =>
          have : n = 0 := by omega
          subst n
          exact ⟨y,eq⟩
        | succ i ih =>
          by_cases first : n = i+1
          · exact ⟨_,first ▸ eq⟩
          obtain ⟨z,hz⟩ := ih (by omega)
          rw [steps i,hz]
          unfold update
          split <;> exact ⟨_,rfl⟩
      have even (i) (hi : n ≤ i) : (v (f i)).2 % 2 = 0 := by
        obtain ⟨z,hz⟩ := later i hi
        simp [hz,v]
      refine ⟨0,rfl,?_,n,fun i hi => Nat.le_of_eq (even i hi)⟩
      exact fun j => ⟨max n j,Nat.le_max_right ..,even _ (Nat.le_max_left ..)⟩
    · have all (i) : ∃ x, f i = .inl x := by
        cases eq : f i with
        | inl x => exact ⟨_,rfl⟩
        | inr y => exact False.elim (switched ⟨_,_,eq⟩)
      obtain ⟨g,eq⟩ := Classical.axiomOfChoice all
      have active (i) : Active (r i).2.1 := by
        apply Classical.byContradiction
        intro h
        have next := steps i
        rw [eq (i+1)] at next
        unfold update at next
        rw [ite_eq_right h] at next
        contradiction
      have stays (i) : good (.inl (g i)) (r i) := eq i ▸ off i
      have sync (i) : g (i+1) = P.update (g i) (token (.inl (g i)) (r i)) := by
        have next := steps i
        rw [eq (i+1),eq i,play_go _ _ (active i)] at next
        exact Sum.inl.inj next
      have fair := P.inf g (fun i => token (.inl (g i)) (r i))
        (fun i no => no (play_step _ _ (stays i) (active i)).1) sync false
      simp only [eq]
      exact fair

theorem ordinary_iff :
    Nonempty ((ordinaryArena ls).Plan (fun u => (t u,D u)) b) ↔
      Accepts t D ∧ Game.Wins (code (fun u => (D u).2)) b start :=
  ⟨fun ⟨P⟩ => ⟨plan_accepts P,plan_wins P⟩,fun ⟨ok,w⟩ => lift_plan ls t D b ok w⟩

theorem ordinary_cost (T : Tree (α × Bool)) (a : Addr → Bool) (gd : Guard T) :
    (∃ D : Address → Ink, Nonempty ((ordinaryArena ls).Plan (fun u => (encode T a u,D u)) b)) ↔ H T b := by
  constructor
  · rintro ⟨D,P⟩ _
    obtain ⟨ok,w⟩ := (ordinary_iff ls _ D _).mp P
    obtain ⟨X,l,eq⟩ := sound T a D ok
    exact ⟨X,l,by simpa only [eq,joint] using w⟩
  · intro h
    obtain ⟨X,l,w⟩ := h gd
    obtain ⟨D,ok,eq⟩ := complete T a X l
    exact ⟨D,(ordinary_iff ls _ D _).mpr ⟨ok,by simpa only [eq,joint] using w⟩⟩

end Cost.Machine.Shape.Instruction
