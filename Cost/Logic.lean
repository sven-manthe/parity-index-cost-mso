import Cost.Sites

/-! A charge-free path relation and the semantic order of the four
blocks. The translation to finite formula codes is separate. -/
namespace Cost.Game
variable {G : Game} (t : G.Tree) (T : G.Table) (p : G.Pos)

/-- Only moves, locations and finite states. The path may be padded
arbitrarily beyond a successful finite witness. -/
def PathWitness (Z : Monadic) :=
  ∃ (q : Nat → G.Pos) (a : Nat → G.Move), q 0 = p ∧
  let chosen i := T.reply (q i) (a i)
  let live i := legal t (q i) (a i) ∧ listed t (q i) (a i) (chosen i) ∧
    q (i+1) = dest t (q i) (a i) (chosen i)
  let clear i := live i ∧ ¬ Marked t T (q i) (a i)
  let act i := action t T (q i) (a i)
  ((∃ n, (legal t (q n) (a n) ∧ ¬ ∃ r, listed t (q n) (a n) r) ∧ ∀ i < n, clear i) ∨
   (∃ n, (∀ i < n, clear i) ∧ live n ∧ Marked t T (q n) (a n) ∧
     ∀ x, Z x ↔ ∃ i < n+1, act i = .pay ∧ x = (q (i+1)).1 ∧
       ∀ j, i < j → j < n+1 → act j ≠ .reset) ∨
   ((∀ i, clear i) ∧ ∃ n, ∀ i ≥ n, act i = .skip))

private def Follows (s : G.Trace) (i : Nat) :=
  legal t (s.v i).1 (s.a i) ∧ listed t (s.v i).1 (s.a i) (T.reply (s.v i).1 (s.a i)) ∧
  (s.v (i+1)).1 = dest t (s.v i).1 (s.a i) (T.reply (s.v i).1 (s.a i))

private def Clean (s : G.Trace) (i : Nat) :=
  Follows t T s i ∧ ¬ Marked t T (s.v i).1 (s.a i)

variable {t T p} {Z : Monadic}

theorem path_iff : Witness t T p Z ↔ PathWitness t T p Z := by
  constructor
  · rintro ⟨s,start,w⟩
    have drop (i) (h : Live t T s i) : Follows t T s i :=
      ⟨h.1,h.2.1,congrArg Prod.fst h.2.2⟩
    have erase (i) (h : Clear t T s i) : Clean t T s i := ⟨drop _ h.1,h.2⟩
    refine ⟨fun i => (s.v i).1,s.a,congrArg Prod.fst start,?_⟩
    rcases w with ⟨n,stop,path⟩ | ⟨n,path,last,mark,eq⟩ | ⟨path,tail⟩
    · exact .inl ⟨n,stop,fun i hi => erase _ (path i hi)⟩
    · exact .inr (.inl ⟨n,fun i hi => erase _ (path i hi),drop _ last,mark,eq⟩)
    · exact .inr (.inr ⟨fun i => erase _ (path i),tail⟩)
  · rintro ⟨q,a,start,w⟩
    let c : Nat → Nat := Nat.rec 0 (fun i z => (action t T (q i) (a i)).pack z)
    let s : G.Trace := ⟨fun i => (q i,c i),a⟩
    have replay (i) (h : Follows t T s i) : Live t T s i :=
      ⟨h.1,h.2.1,Prod.ext h.2.2 rfl⟩
    have lift (i) (h : Clean t T s i) : Clear t T s i := ⟨replay _ h.1,h.2⟩
    refine ⟨s,Prod.ext start rfl,?_⟩
    rcases w with ⟨n,stop,path⟩ | ⟨n,path,last,mark,eq⟩ | ⟨path,tail⟩
    · exact .inl ⟨n,stop,fun i hi => lift _ (path i hi)⟩
    · exact .inr (.inl ⟨n,fun i hi => lift _ (path i hi),replay _ last,mark,eq⟩)
    · exact .inr (.inr ⟨fun i => lift _ (path i),tail⟩)

/-- One global bound. The common decoration is chosen once per input,
before seeing the response table. The relations D, R and joint alphabet
decoding are arbitrary semantic parameters here. -/
theorem four_blocks {I X : Type} [Nonempty X] (joint : I → X → G.Tree)
    (D : I → Prop) (R : I → X → Prop) (p : G.Pos) (b : Nat) :
    (∀ i, D i → ∃ x, R i x ∧ Wins (joint i x) b p) ↔
    (∀ i, ∃ x, ∀ T, ∃ Z,
      (D i → R i x ∧ (Valid (joint i x) T → PathWitness (joint i x) T p Z)) ∧
        AtMost Z b) := by
  have empty : AtMost (fun _ => False) b := ⟨[],Nat.zero_le _,by simp⟩
  constructor
  · intro win i
    by_cases ok : D i
    · obtain ⟨x,rx,w⟩ := win i ok
      refine ⟨x,fun T => ?_⟩
      by_cases good : Valid (joint i x) T
      · obtain ⟨Z,h,small⟩ := table_set_iff.mp w T good
        exact ⟨Z,fun _ => ⟨rx,fun _ => path_iff.mp h⟩,small⟩
      · exact ⟨_,fun _ => ⟨rx,fun h => False.elim (good h)⟩,empty⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty X),fun _ => ⟨_,fun h => False.elim (ok h),empty⟩⟩
  · intro all i ok
    obtain ⟨x,answer⟩ := all i
    obtain ⟨_,test,_⟩ := answer ⟨fun _ _ => 0,fun _ _ => false⟩
    refine ⟨x,(test ok).1,table_set_iff.mpr ?_⟩
    intro T good
    obtain ⟨Z,a,le⟩ := answer T
    exact ⟨Z,path_iff.mpr ((a ok).2 good),le⟩

end Cost.Game
