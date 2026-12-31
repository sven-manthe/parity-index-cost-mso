import Index.Factor

/-! Compile position-dependent initialization into one common initial
label. Its first lookup also consumes the offer at that very address. -/
namespace Index.Factor

variable {G : Game} {m h : Nat} {t : Tree G} {T : Table G m}
    {init : Pos G → Fin m} {x₀ : Pos G}

def readLabel (init : Pos G → Fin m) (x : Pos G) (i : Fin (m+1)) : Fin m :=
  Fin.cases (init x) id i

def dispatch (init : Pos G → Fin m) (T : Table G m) : Table G (m+1) :=
  fun x i a => (T x (readLabel init x i) a).map (fun p => (p.1,p.2.succ))

theorem Legal.dispatch (leg : Legal t T) (init : Pos G → Fin m) :
    Legal t (dispatch init T) := by
  intro x i a hen can
  obtain ⟨r,j,hr,ht⟩ := leg x (readLabel init x i) a hen can
  exact ⟨r,j.succ,hr,by simp [Factor.dispatch,ht]⟩

abbrev follows (t : Tree G) (T : Table G m) (x₀ : Pos G) (i₀ : Fin m) :=
  Reach t (fun _ _ _ => True) (fun x i a r j => T x i a = some (r,j)) x₀ i₀

theorem dispatch_projects {w : History G} {x : Pos G} {i : Fin (m+1)}
    (p : follows t (dispatch init T) x₀ 0 w x i) :
    follows t T x₀ (init x₀) w x (readLabel init x i) := by
  induction p with
  | start => exact .start
  | @extend w x i a r j _ hen _ hr reply ih =>
    change dispatch init T x i a = some (r,j) at reply
    simp only [dispatch, Option.map_eq_some_iff,Prod.mk.injEq] at reply
    obtain ⟨⟨r',j'⟩,ht,rfl,rfl⟩ := reply
    simpa [readLabel] using
      (show follows t T x₀ (init x₀) (w ++ [(x,a,r')]) (nextPos t x a r') j' from
        .extend ih hen trivial hr ht)

theorem Spoils.dispatch (bad : Spoils t T (init x₀) x₀ h) :
    Spoils t (dispatch init T) 0 x₀ h := by
  constructor
  · intro w x i p
    exact bad.1 w x _ (dispatch_projects p)
  · intro π inf
    apply bad.2 π
    intro n
    obtain ⟨x,i,p⟩ := inf n
    exact ⟨x,_,dispatch_projects p⟩

theorem Safe.mono {w : History G} {k : Nat} (hs : Safe t h w) (le : h ≤ k) :
    Safe t k w := fun p e a b bs hp he eq good =>
  Nat.le_trans (hs p e a b bs hp he eq good) le

theorem Spoils.weaken {k : Nat} {i : Fin m} (bad : Spoils t T i x₀ h) (le : k ≤ h) :
    Spoils t T i x₀ k :=
  ⟨fun w x j p safe => bad.1 w x j p (safe.mono le),
   fun π inf safe => bad.2 π inf (fun n => (safe n).mono le)⟩

/-- The induction can aim at the entire losing set at once, with a
private initialization function, and may spoil max(1,h). -/
def WithInit (G : Game) (m : Nat) (f : Nat → Nat) : Prop :=
  ∀ (tree : Tree G) (h : Nat),
    ∃ (init : Pos G → Fin m) (T : Table G m), Legal tree T ∧
      ∀ x, ¬ EveWins tree x (f h) → Spoils tree T (init x) x (max 1 h)

theorem WithInit.compile {f : Nat → Nat} (ih : WithInit G m f)
    (mono : ∀ a b, a ≤ b → f a ≤ f b) : Works G (m+1) f := by
  refine ⟨by omega,mono,0,?_⟩
  intro tree R h lost
  obtain ⟨init,T,leg,bad⟩ := ih tree h
  exact ⟨_,leg.dispatch init,fun x hx =>
    (bad x (lost x hx)).dispatch.weaken (Nat.le_max_right _ _)⟩
end Index.Factor
