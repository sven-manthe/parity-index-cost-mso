import Cost.MachineBinary

/-! One positive cardinality test for either side of the external
comparison. A restart query gives a round and a proposed end node.
An invalid selection requires nothing. -/
namespace Cost.Machine.Shape
open Row Row.Binary

variable {α C : Type} [Inhabited α] (M : System α C) (t : Full α)

def secondBit (u : Address) (i : Nat) :=
  M.second (t (along u i)).data.2.1

def ones (u : Address) (L : Nat) : Monadic :=
  fun v => ∃ i < L, secondBit M t u i = true ∧ v = along u i

def listed (u : Address) : Nat → List Address
  | 0 => []
  | L+1 => if secondBit M t u L then along u L :: listed u L else listed u L

theorem mem_listed (u v : Address) (L : Nat) :
    v ∈ listed M t u L ↔ ones M t u L v := by
  induction L with
  | zero => simp [listed,ones]
  | succ L ih =>
    unfold ones at *
    rw [Nat.exists_lt_succ_right,listed]
    cases secondBit M t u L <;> simp [ih,or_comm]

theorem listed_spec (u : Address) (L : Nat) :
    (listed M t u L).Nodup ∧ (listed M t u L).length =
      count M (fun h => (t (along u h)).data.2) L := by
  induction L with
  | zero => simp [listed,count]
  | succ L ih =>
    have fresh : along u L ∉ listed M t u L := by
      intro dup
      obtain ⟨i,lt,_,same⟩ := (mem_listed ..).mp dup
      have := congrArg List.length same
      simp [along] at this
      omega
    rw [listed,count]
    change _ ∧ _ = _ + (secondBit M t u L).toNat
    cases secondBit M t u L <;> simp [ih,fresh]

theorem ones_iff (u : Address) (L b : Nat) :
    AtMost (ones M t u L) b ↔ count M (fun h => (t (along u h)).data.2) L ≤ b := by
  obtain ⟨nd,len⟩ := listed_spec M t u L
  rw [← len]
  constructor
  · rintro ⟨xs,le,sub⟩
    exact Nat.le_trans (nd.length_le_of_subset (l₂ := xs)
      (fun x hx => sub x ((mem_listed ..).mp hx))) le
  · exact fun h => ⟨_,h,fun _ => (mem_listed ..).mpr⟩

def CountMatrix (u v : Address) (Z : Monadic) :=
  RawGuard t → t u = .row true → t v = .finish →
    ∀ L, v = along u L → ∀ z, Z z ↔ ones M t u L z

theorem counter_query (b : Nat) :
    Counter M t b ↔ ∀ u v, ∃ Z, CountMatrix M t u v Z ∧ AtMost Z b := by
  constructor
  · intro small u v
    by_cases valid : RawGuard t ∧ t u = .row true ∧ t v = .finish ∧ ∃ L, v = along u L
    · obtain ⟨gd,row,stop,L,rfl⟩ := valid
      refine ⟨ones M t u L,?_,(ones_iff ..).mpr (small gd u row L stop)⟩
      intro _ _ _ l same z
      have := congrArg List.length same
      simp [along] at this
      rw [this]
    · exact ⟨fun _ => False,fun gd row stop l same =>
        False.elim (valid ⟨gd,row,stop,l,same⟩),[],Nat.zero_le _,by simp⟩
  · intro query gd u row L stop
    obtain ⟨Z,h,small⟩ := query u (along u L)
    have eq : Z = ones M t u L := funext fun z => propext (h gd row stop L rfl z)
    exact (ones_iff ..).mp (eq ▸ small)

def GameMatrix (X : Deco) (U : game.Table) (Z : Monadic) :=
  RawGuard t → Legal (parse t) X ∧
    (Game.Valid (joint (parse t) X) U → Game.PathWitness (joint (parse t) X) U start Z)

theorem game_query (b : Nat) :
    FixedCost t b ↔ ∃ X, ∀ U, ∃ Z, GameMatrix t X U Z ∧ AtMost Z b := by
  rw [fixed_parse]
  constructor
  · intro h
    by_cases gd : RawGuard t
    · have eq := reconstruct gd.1 gd.2.1
      have guard := (raw_guard (parse t) (starts t)).mp (eq ▸ gd)
      obtain ⟨X,l,w⟩ := h gd guard.guard
      refine ⟨X,fun U => ?_⟩
      by_cases good : Game.Valid (joint (parse t) X) U
      · obtain ⟨Z,path,small⟩ := Game.table_set_iff.mp w U good
        exact ⟨Z,fun _ => ⟨l,fun _ => Game.path_iff.mp path⟩,small⟩
      · exact ⟨fun _ => False,fun _ => ⟨l,fun e => False.elim (good e)⟩,[],Nat.zero_le _,by simp⟩
    · exact ⟨fun _ => .length,fun _ =>
        ⟨fun _ => False,fun g => False.elim (gd g),[],Nat.zero_le _,by simp⟩⟩
  · rintro ⟨X,all⟩ gd _
    obtain ⟨_,ok,_⟩ := all ⟨fun _ _ => 0,fun _ _ => false⟩
    refine ⟨X,(ok gd).1,Game.table_set_iff.mpr ?_⟩
    intro U good
    obtain ⟨Z,h,small⟩ := all U
    exact ⟨Z,Game.path_iff.mpr ((h gd).2 good),small⟩

def Matrix : Option Deco → game.Table × Address × Address → Monadic → Prop
  | none,(_,u,v),Z => CountMatrix M t u v Z
  | some X,(U,_,_),Z => GameMatrix t X U Z

/-- A single initial existential choice of the game or count branch.
No other size test is hidden in the matrix. -/
theorem minimum_query (b : Nat) :
    Minimum M t b ↔ ∃ X, ∀ U, ∃ Z, Matrix M t X U Z ∧ AtMost Z b := by
  rw [Minimum,game_query,counter_query]
  constructor
  · rintro (⟨X,h⟩|h)
    · exact ⟨some X,fun U => h U.1⟩
    · exact ⟨none,fun U => h U.2.1 U.2.2⟩
  · rintro ⟨_|X,h⟩
    · exact .inr (fun u v => h (⟨fun _ _ => 0,fun _ _ => false⟩,u,v))
    · exact .inl ⟨X,fun U => h (U,[],[])⟩

end Cost.Machine.Shape
