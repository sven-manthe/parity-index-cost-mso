import Cost.ProjectionRegular
import Cost.MachineCosts
import Cost.Reduction

namespace Cost.Projection
open Index Index.Round
open Cost.Machine Cost.Machine.Shape
open Cost.Row

variable {α C : Type} [DecidableEq α] {w : Nat}

/-- A finite game on a typed source alphabet. Decoding the numeric
input before applying the joint label also handles repeated entries
in its finite alphabet listing. -/
structure RowSource (α : Type) (w : Nat) where
  game : Cost.Game
  root : Fin game.states
  label : Symbol α → Code.Decoration w → Fin game.letters

variable (symbols : Listing α) (R : RowSource α w)

def RowSource.source : Source (alphabet symbols).elems.length w where
  game := R.game
  root := R.root
  label a := R.label ((alphabet symbols).read a)

/-- Obligations of the guard, instruction checker and length fallback.
On a guarded input, the fixed-cap game must have exactly the existential
effect of the legal row instructions. The fallback is pointwise on every
individual decoration, including inputs failing the guard. -/
structure RowSource.Correct : Prop where
  fallback : ∀ t D, ∃ b, (R.source symbols).privateCap t D b
  outside : ∀ t, ¬ RawGuard t → (R.source symbols).projectGame (numInput symbols t) 0
  sound : ∀ T restart b D, Guarded T restart →
    (R.source symbols).privateCap (numInput symbols (encode T restart)) D b →
    ∃ X, Row.Legal T X ∧ Cost.Game.Wins (Row.Binary.joint T X) b Row.Binary.start
  complete : ∀ T restart b X, Guarded T restart → Row.Legal T X →
    Cost.Game.Wins (Row.Binary.joint T X) b Row.Binary.start →
    ∃ D, (R.source symbols).privateCap (numInput symbols (encode T restart)) D b

theorem private_mono {G : Cost.Game} {t : G.Tree} {p : G.Pos} {a b : Nat}
    (hle : a ≤ b) (win : G.Wins t a p) : G.Wins t b p := by
  apply Cost.Game.plain_iff.mpr
  intro T ok
  obtain ⟨s,start,w⟩ := Cost.Game.wins_cheap win ok
  refine ⟨s,start,?_⟩
  rcases w with ⟨n,stop,live,cap⟩ | ⟨live,quiet,cap⟩
  · exact .inl ⟨n,stop,live,fun i hi => Nat.le_trans (cap i hi) hle⟩
  · exact .inr ⟨live,quiet,fun i => Nat.le_trans (cap i) hle⟩

namespace RowSource
variable {symbols R}

theorem correct_encoded (ok : Correct symbols R) (T : Tree (α × Bool))
    (restart : Addr → Bool) (b : Nat) :
    (R.source symbols).projectGame (numInput symbols (encode T restart)) b ↔
      Fixed H T restart b := by
  constructor
  · rintro ⟨D,win⟩ gd
    obtain ⟨X,l,w⟩ := ok.sound T restart b D gd win
    exact fun _ => ⟨X,l,w⟩
  · intro win
    by_cases gd : Guarded T restart
    · obtain ⟨X,l,w⟩ := win gd gd.guard
      exact ok.complete T restart b X gd l w
    · obtain ⟨D,w⟩ := ok.outside (encode T restart) (fun h => gd ((raw_guard ..).mp h))
      exact ⟨D,private_mono (Nat.zero_le _) w⟩

theorem projectGame_raw (t : InputTree (alphabet symbols).elems.length) (b : Nat) :
    (R.source symbols).projectGame t b ↔
    (R.source symbols).projectGame (numInput symbols (rawInput symbols t)) b := by
  have eq (D : Code.Address → Code.Decoration w) :
      Code.joint (R.source symbols).label t D =
      Code.joint (R.source symbols).label (numInput symbols (rawInput symbols t)) D := by
    funext a
    change R.label ((alphabet symbols).read (t a)) (D a) =
      R.label ((alphabet symbols).read ((alphabet symbols).code ((alphabet symbols).read (t a)))) (D a)
    rw [Listing.read_code]
  unfold Source.projectGame Source.privateCap
  simp only [eq]

variable [Inhabited α]

theorem correct_raw (ok : Correct symbols R)
    (t : InputTree (alphabet symbols).elems.length) (b : Nat) :
    (R.source symbols).projectGame t b ↔ FixedCost (rawInput symbols t) b := by
  rw [projectGame_raw]
  let raw := rawInput symbols t
  by_cases gd : RawGuard raw
  · obtain ⟨T,restart,_,eq⟩ := (structural_iff raw).mp ⟨gd.1,gd.2.1⟩
    change (R.source symbols).projectGame (numInput symbols raw) b ↔ FixedCost raw b
    rw [eq,correct_encoded ok,fixed_iff]
  · constructor
    · exact fun _ h => False.elim (gd h)
    · intro _
      obtain ⟨D,w⟩ := ok.outside _ gd
      exact ⟨D,private_mono (Nat.zero_le _) w⟩

variable (M : System α C) (A : Scans α) (E : Inputs)

theorem projected_bounded (ok : Correct symbols R) (scan : Recognizes M A E) :
    (∃ k, ∀ t, (safetyAut symbols (safety A)).accepts t → (R.source symbols).project t k) ↔
      ∃ b, Uniform M H E b := by
  rw [Source.project_bounded]
  constructor
  · rintro ⟨b,bd⟩
    refine ⟨b,(uniform_iff M A E scan b).mp ?_⟩
    intro raw accepted
    have acceptedNum := (safetyAut_iff symbols (safety A) _).mpr
      (show (safety A).Accepts (rawInput symbols (numInput symbols raw)) from by rwa [raw_num])
    have h := (correct_raw ok _ b).mp (bd _ acceptedNum)
    rwa [raw_num] at h
  · rintro ⟨b,bd⟩
    refine ⟨b,fun t accepted => (correct_raw ok t b).mpr ?_⟩
    exact (uniform_iff M A E scan b).mpr bd _
      ((safetyAut_iff symbols (safety A) t).mp accepted)

end RowSource

/-- Uniform two-way comparison on regular inputs only. -/
structure Representative {l w : Nat} (F : Source l w) (S : STree l) : Prop where
  up : ∀ b, ∃ k, ∀ t, (∃ n, Generated t n) → F.project t b → ¬ S.high t k
  down : ∀ k, ∃ b, ∀ t, (∃ n, Generated t n) → ¬ S.high t k → F.project t b

variable {symbols R}
variable [Inhabited α] (M : System α C) (A : Scans α) (E : Inputs)

theorem representative_test (ok : R.Correct symbols) (scan : Recognizes M A E)
    {S : STree (alphabet symbols).elems.length} (rep : Representative (R.source symbols) S) :
    Limit.trees.adapt.test S (guard (safetyAut symbols (safety A))) = true ↔
      ∃ b, Uniform M H E b := by
  let domain := safetyAut symbols (safety A)
  change Limit.trees.adapt.test S (guard domain) = true ↔ _
  constructor
  · intro yes
    obtain ⟨k,small⟩ := (guard_test Limit.trees.adapt S domain).mp yes
    obtain ⟨b,compare⟩ := rep.down k
    let n := GameWord.down R.game R.root b
    have stopBound : Bound M E n := by
      intro x j input
      apply (haltsBy_iff ..).mpr
      intro long
      obtain ⟨T,restart,regular,dom,gd,exact,_⟩ := game_witness M E (n := n+1)
        (Nat.succ_pos _) input long
      let t := numInput symbols (encode T restart)
      have safe : domain.accepts t := (safetyAut_iff symbols (safety A) t).mpr
        (by simpa only [t,raw_num] using (encoded_domain M A E scan gd).mpr dom)
      have finiteGen := encode_regular symbols regular
      have cap := (R.source symbols).project_down (compare t finiteGen (small t safe))
      have impossible := (exact n).mp ((RowSource.correct_encoded ok ..).mp cap)
      exact Nat.not_succ_le_self n impossible
    exact ⟨_,Width.time_upper row_width stopBound⟩
  · intro bd
    obtain ⟨b,small⟩ := (RowSource.projected_bounded M A E ok scan).mpr bd
    obtain ⟨k,test⟩ := rep.up b
    cases decision : Limit.trees.adapt.test S (guard domain)
    · obtain ⟨c,witness⟩ := Limit.regular_witness S domain decision
      obtain ⟨t,member,high,reg⟩ := witness k
      exact False.elim (test t ⟨_,reg⟩ (small t member) high)
    · rfl

end Cost.Projection
