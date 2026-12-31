import Index.Reset
import Index.HitGame

/-!
At a greatest odd target a reset is available after the first exit. We restart from a
winning successor of the modified first offer. This uses the residual
strategy of a winner only to prove that such successors are winning.
-/
namespace Index.Factor.Odd

variable {G : Game} {t : Tree G} {b : Nat} {x₀ : Pos G}

abbrev pref {α : Type} (π : Nat → α) (n : Nat) := (List.range n).map π

theorem pref_add {α : Type} (π : Nat → α) (k n : Nat) :
    pref π (k+n) = pref π k ++ pref (fun i => π (k+i)) n := by
  simp [pref,List.range_add,Function.comp_def]

theorem pref_succ {α : Type} (π : Nat → α) (n : Nat) :
    pref π (n+1) = pref π n ++ [π n] := by
  simp [pref,List.range_succ]

theorem unsnoc {M : Type} {offer : History G → Pos G → Offer G → Prop}
    {answer : Pos G → M → Offer G → Reply G → M → Prop}
    {i₀ j : M} {w : History G} {z : Step G} {y : Pos G}
    (p : Reach t offer answer x₀ i₀ (w ++ [z]) y j) :
    ∃ i, Reach t offer answer x₀ i₀ w z.1 i ∧ enabled t z.1 z.2.1 ∧
      offer w z.1 z.2.1 ∧ listed t z.1 z.2.1 z.2.2 ∧
      answer z.1 i z.2.1 z.2.2 j ∧ y = nextPos t z.1 z.2.1 z.2.2 := by
  generalize eq : w ++ [z] = v at p
  cases p with
  | start => simp at eq
  | extend q en off hr ans =>
    obtain ⟨rfl,e⟩ := List.append_inj' eq rfl
    cases List.singleton_inj.mp e
    exact ⟨_,q,en,off,hr,ans,rfl⟩

theorem parity_tail {π : Nat → Step G} (hp : Parity π) (k : Nat) :
    Parity (fun i => π (k+i)) := by
  obtain ⟨e,he,recurs,n,upper⟩ := hp
  refine ⟨e,he,?_,n,fun i hi => upper _ (by omega)⟩
  intro l
  obtain ⟨i,hi,eq⟩ := recurs (k+l)
  exact ⟨i-k,by omega,by simpa [show k+(i-k) = i by omega] using eq⟩

theorem parity_of_tail {π : Nat → Step G} (k : Nat)
    (hp : Parity (fun i => π (k+i))) : Parity π := by
  obtain ⟨e,he,recurs,n,upper⟩ := hp
  refine ⟨e,he,?_,k+n,?_⟩
  · intro l
    obtain ⟨i,hi,eq⟩ := recurs l
    exact ⟨k+i,by omega,eq⟩
  · intro i hi
    simpa [show k+(i-k) = i by omega] using upper (i-k) (by omega)

abbrev play (t : Tree G) (σ : Eve G) (x : Pos G) :=
  Reach t (fun w y a => σ w y = some a) (fun _ _ _ _ _ => True) x ()

def wins (t : Tree G) (b : Nat) (x : Pos G) (σ : Eve G) : Prop :=
  (∀ w y i, play t σ x w y i → Safe t b w ∧ ∃ a, enabled t y a ∧ σ w y = some a) ∧
  ∀ π, Infinite (play t σ x) π → Parity π

def Top (a : Offer G) := a.2.val = G.width

def Resettable (t : Tree G) (b : Nat) (x : Pos G) :=
  ∃ a, enabled t x a ∧ Top a ∧ ∀ r, listed t x a r → EveWins t (nextPos t x a r) b

/-- All responses to a winner's first move lead to winning positions.
Changing only its target preserves both the replies and their endpoints. -/
theorem resettable (win : EveWins t x₀ b) : Resettable t b x₀ := by
  obtain ⟨σ,good,par⟩ := win
  obtain ⟨_,a,en,off⟩ := good [] x₀ () .start
  refine ⟨(a.1,Fin.last _),en,rfl,fun r hr => ?_⟩
  let z : Step G := (x₀,a,r)
  let τ : Eve G := fun w y => σ (z :: w) y
  have lift {w y i} (p : play t τ (nextPos t x₀ a r) w y i) :
      play t σ x₀ (z :: w) y i := by
    induction p with
    | start => exact .extend .start en off hr trivial
    | extend _ h₁ h₂ h₃ _ ih => exact .extend ih h₁ h₂ h₃ trivial
  change EveWins t (nextPos t x₀ a r) b
  refine ⟨τ,fun w y i p => ?_,fun π inf => ?_⟩
  · obtain ⟨safe,rest⟩ := good _ _ _ (lift p)
    exact ⟨safe.tail (x := [z]),rest⟩
  · let ρ := fun n => Nat.casesOn (motive := fun _ => Step G) n z π
    have pinf : Infinite (play t σ x₀) ρ := by
      intro n
      cases n with
      | zero => exact ⟨_,_,.start⟩
      | succ n =>
        obtain ⟨y,i,p⟩ := inf n
        rw [List.range_succ_eq_map,List.map_cons,List.map_map]
        exact ⟨y,i,lift p⟩
    simpa [Nat.add_comm,ρ] using parity_tail (par ρ pinf) 1

/-- Before the reset, the full history is passed to the policy. After
the reset, remember its actual endpoint and the suffix played from it. -/
private def advance (t : Tree G) : Option (Pos G × History G) → Step G →
    Option (Pos G × History G)
  | none, z => if z.2.1.2.val = G.width then some (nextPos t z.1 z.2.1 z.2.2,[]) else none
  | some (y,w), z => some (y,w ++ [z])

private def stage (t : Tree G) (w : History G) := w.foldl (advance t) none

private theorem next_stage (t : Tree G) (w : History G) (z : Step G) :
    stage t (w ++ [z]) = advance t (stage t w) z := by
  simp [stage,List.foldl_append]

private theorem after_stage {w : History G} {y : Pos G} (st : stage t w = some (y,[]))
    (v : History G) : stage t (w ++ v) = some (y,v) := by
  unfold stage at *
  rw [List.foldl_append,st]
  suffices ∀ u : History G, v.foldl (advance t) (some (y,u)) = some (y,u ++ v) by
    exact this []
  induction v with
  | nil => simp
  | cons z v ih =>
    intro u
    rw [List.foldl_cons,advance,ih]
    simp

def Ready (t : Tree G) (b : Nat) (R : History G → Pos G → Prop)
    (w : History G) (x : Pos G) :=
  R w x ∨ Safe t b w ∧ Resettable t b x

/-- A safe policy until an exit suffices, provided that on every exit
a reset is available and every stream whose prefixes all belong
to R satisfies parity. At a terminal offer neither phase adds a pair. -/
theorem splice (odd : (G.lo + G.width) % 2 = 1)
    (R : History G → Pos G → Prop) (start : Ready t b R [] x₀)
    (step : ∀ w x, R w x → Safe t b w ∧
      ∃ a, enabled t x a ∧ ¬Top a ∧ ∀ r, listed t x a r →
        Ready t b R (w ++ [(x,a,r)]) (nextPos t x a r))
    (par : ∀ π, (∀ n, ∃ x, R (pref π n) x) → Parity π) :
    EveWins t x₀ b := by
  classical
  have winners : ∀ y, ∃ σ, EveWins t y b → wins t b y σ := by
    intro y
    by_cases h : EveWins t y b
    · obtain ⟨σ,hσ⟩ := h
      exact ⟨σ,fun _ => hσ⟩
    · exact ⟨fun _ _ => none,fun p => False.elim (h p)⟩
  obtain ⟨σ,hσ⟩ := Classical.axiomOfChoice winners
  have plans : ∀ w x, ∃ o : Option (Offer G), Ready t b R w x →
      Safe t b w ∧ ∃ a, enabled t x a ∧ o = some a ∧
        ((Top a ∧ ∀ r, listed t x a r → EveWins t (nextPos t x a r) b) ∨
         (¬Top a ∧ R w x ∧ ∀ r, listed t x a r →
           Ready t b R (w ++ [(x,a,r)]) (nextPos t x a r))) := by
    intro w x
    by_cases h : Ready t b R w x
    · rcases h with hr | ⟨safe,a,en,top,hwin⟩
      · obtain ⟨safe,a,en,low,stay⟩ := step w x hr
        exact ⟨some a,fun _ => ⟨safe,a,en,rfl,.inr ⟨low,hr,stay⟩⟩⟩
      · exact ⟨some a,fun _ => ⟨safe,a,en,rfl,.inl ⟨top,hwin⟩⟩⟩
    · exact ⟨none,fun p => False.elim (h p)⟩
  obtain ⟨plan,rule⟩ := Classical.axiomOfChoice
    (fun w => Classical.axiomOfChoice (plans w))
  let τ : Eve G := fun w x => match stage t w with
    | none => plan w x
    | some (y,v) => σ y v x
  have inv {w x i} (p : play t τ x₀ w x i) :
      match stage t w with
      | none => Ready t b R w x
      | some (y,v) => EveWins t y b ∧ play t (σ y) y v x () ∧
        ∃ u z, w = u ++ z :: v ∧ Safe t b u ∧ Top z.2.1 := by
    induction p with
    | start => exact start
    | @extend w x i a r j _ en off hr _ ih =>
      change τ w x = some a at off
      rw [next_stage]
      cases st : stage t w with
      | none =>
        simp only [τ,st] at off
        rw [st] at ih
        obtain ⟨safe,a',_,eq,h⟩ := rule w x ih
        have := Option.some.inj (off.symm.trans eq)
        subst a'
        rcases h with ⟨top,win⟩ | ⟨low,_,stay⟩
        · unfold Top at top
          simp only [advance,top,ite_true]
          exact ⟨win r hr,.start,w,(x,a,r),rfl,safe,top⟩
        · unfold Top at low
          simp only [advance,low,ite_false]
          exact stay r hr
      | some yv =>
        obtain ⟨y,v⟩ := yv
        simp only [τ,st] at off
        rw [st] at ih
        obtain ⟨win,q,u,z,eq,safe,top⟩ := ih
        exact ⟨win,.extend q en off hr trivial,u,z,by simp [eq],safe,top⟩
  refine ⟨τ,fun w x i p => ?_,fun π inf => ?_⟩
  · have h := inv p
    cases st : stage t w with
    | none =>
      rw [st] at h
      obtain ⟨safe,a,en,eq,_⟩ := rule w x h
      exact ⟨safe,a,en,by simp [τ,st,eq]⟩
    | some yv =>
      obtain ⟨y,v⟩ := yv
      rw [st] at h
      obtain ⟨win,q,u,z,eq,safe,top⟩ := h
      obtain ⟨sv,a,en,off⟩ := (hσ y win).1 _ _ _ q
      have ht : target z = G.lo + G.width := congrArg (G.lo + ·) top
      refine ⟨?_,a,en,by simp [τ,st,off]⟩
      rw [eq]
      exact safe.join_odd sv ht (ht.symm ▸ odd)
  · by_cases occurs : ∃ k y, stage t (pref π k) = some (y,[])
    · obtain ⟨k,y,st⟩ := occurs
      obtain ⟨x,i,p⟩ := inf k
      have h := inv p
      rw [st] at h
      apply parity_of_tail k
      apply (hσ y h.1).2
      intro n
      obtain ⟨x',i',p'⟩ := inf (k+n)
      change play t τ x₀ (pref π (k+n)) x' i' at p'
      have h' := inv p'
      rw [pref_add π k n,after_stage st] at h'
      exact ⟨_,_,h'.2.1⟩
    · have before (n : Nat) : stage t (pref π n) = none := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pref_succ,next_stage,ih,advance]
          split
          · next top =>
            exfalso
            apply occurs
            refine ⟨n+1,nextPos t (π n).1 (π n).2.1 (π n).2.2,?_⟩
            rw [pref_succ,next_stage,ih,advance,ite_eq_left top]
          · rfl
      apply par
      intro n
      obtain ⟨x,i,p⟩ := inf (n+1)
      change play t τ x₀ (pref π (n+1)) x i at p
      rw [pref_succ π n] at p
      obtain ⟨_,q,_,off,_⟩ := unsnoc p
      have h := inv q
      rw [before] at h
      obtain ⟨_,a,_,eq,act⟩ := rule _ _ h
      change τ (pref π n) (π n).1 = some (π n).2.1 at off
      simp only [τ,before] at off
      have := Option.some.inj (off.symm.trans eq)
      subst a
      rcases act with ⟨top,_⟩ | ⟨_,hr,_⟩
      · have hb := before (n+1)
        unfold Top at top
        rw [pref_succ,next_stage,before,advance,ite_eq_left top] at hb
        contradiction
      · exact ⟨_,hr⟩

/-- The non-winning set at cap b is closed under some reply to each
enabled move. This also excludes an immediate success for Eve. -/
theorem staying (odd : (G.lo + G.width) % 2 = 1) (hx : ¬EveWins t x₀ b)
    (a : Offer G) (en : enabled t x₀ a) :
    ∃ r, listed t x₀ a r ∧ ¬EveWins t (nextPos t x₀ a r) b := by
  apply Classical.byContradiction
  intro no
  apply hx
  apply splice odd (fun _ _ => False)
  · refine .inr ⟨HitGame.empty_safe t b,(a.1,Fin.last _),en,rfl,fun r hr => ?_⟩
    exact Classical.byContradiction (fun h => no ⟨r,hr,h⟩)
  · exact fun _ _ h => False.elim h
  · intro π inf
    obtain ⟨_,h⟩ := inf 0
    exact False.elim h

end Index.Factor.Odd
