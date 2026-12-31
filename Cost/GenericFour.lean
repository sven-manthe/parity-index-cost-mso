import Cost.GenericCompiledPath
import Cost.BlockOrder

/-! The universal response rows use one track per entry in a finite
listing. Ill-formed encodings have no response obligation. -/
namespace Cost.Generic
open Index Index.Factor
open Cost.Syntax
open Cost.Game

variable (G : Game)

abbrev RowCount := (rowListing G).elems.length
abbrev Names (x y : Nat) := Four.Names x y (RowCount G) 1

def bits {V : Type} {n k : Nat} (i : Fin n) (key : Fin k → V) (b : Fin k → Bool) : FO V n :=
  FO.every (List.finRange k) (fun j => if b j then .member i (key j) else .neg (.member i (key j)))

theorem bits_iff {V : Type} {n k : Nat} (i : Fin n) (key : Fin k → V) (b : Fin k → Bool)
    (t : Addr → V → Bool) (ρ : Fin n → Addr) :
    (bits i key b).eval t ρ ↔ (fun j => t (ρ i) (key j)) = b := by
  rw [bits,FO.eval_every,funext_iff]
  apply forall_congr'
  intro j
  simp only [List.mem_finRange,true_implies]
  cases h : b j
  · exact Bool.eq_false_iff.symm
  · rfl

def pickLetter {x y : Nat} (joint : Four.Block x → Four.Block y → Fin G.letters)
    {n : Nat} (i : Fin n) (a : Fin G.letters) : FO (Names G x y) n :=
  FO.some (((Four.letters x).prod (Four.letters y)).elems.filter (fun z => decide (joint z.1 z.2 = a)))
    (fun z => (bits i Sum.inl z.1).conj (bits i (fun j => .inr (.inl j)) z.2))

def rowBit {x y : Nat} (j : Fin (RowCount G)) : Names G x y := .inr (.inr (.inl j))
def markBit {x y : Nat} : Names G x y := .inr (.inr (.inr 0))

def pickRow {x y : Nat} {n : Nat} (i : Fin n) (r : Row G) : FO (Names G x y) n :=
  letI : DecidableEq (G.Move → G.Reply × Bool) := Listing.decFunc (.fin _)
  letI : DecidableEq (Row G) := Listing.decFunc (.fin _)
  FO.some ((List.finRange (RowCount G)).filter (fun j => decide ((rowListing G).read j = r)))
    (fun j => .member i (rowBit G j))

def encodingF {x y : Nat} : FO (Names G x y) 0 :=
  FO.all (exactlyOne (Listing.fin (RowCount G)) (fun j => .member 0 (rowBit G j)))

def query {x y : Nat} (joint : Four.Block x → Four.Block y → Fin G.letters) :
    Queries G (Names G x y) where
  letter := pickLetter G joint
  row := pickRow G
  mark i := .member i (markBit G)

def validRow (a : Fin G.letters) (row : Row G) :=
  (List.finRange G.states).all fun q => (List.finRange G.moves).all fun m =>
    !(G.enabled a q m && (List.finRange (G.replies+1)).any (G.offered a q m)) ||
      G.offered a q m (row q m).1

def validF {V : Type} (R : Queries G V) : FO V 0 :=
  FO.all (FO.some (((Listing.fin G.letters).prod (rowListing G)).elems.filter
    (fun p => validRow G p.1 p.2)) (fun p => (R.letter 0 p.1).conj (R.row 0 p.2)))

theorem validF_iff {V : Type} (R : Queries G V) (t : Addr → V → Bool) (tree : G.Tree) (table : G.Table)
    (letters : ∀ n (ρ : Fin n → Addr) i a, (R.letter i a).eval t ρ ↔ tree (ρ i) = a)
    (rows : ∀ n (ρ : Fin n → Addr) i r, (R.row i r).eval t ρ ↔
      (fun q a => (table.reply (ρ i,q) a,table.flag (ρ i,q) a)) = r) :
    (validF G R).eval t Fin.elim0 ↔ Valid tree table := by
  have check (u : Addr) :
      validRow G (tree u) (fun q a => (table.reply (u,q) a,table.flag (u,q) a)) = true ↔
      ∀ (q : Fin G.states) a, legal tree (u,q) a → (∃ r, Game.listed tree (u,q) a r) →
        Game.listed tree (u,q) a (table.reply (u,q) a) := by
    simp only [validRow,List.all_eq_true,List.mem_finRange,true_implies]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro a
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
      List.any_eq_true,List.mem_finRange,true_and,legal,Game.listed,Classical.or_iff_not_imp_left,
      Classical.not_not,and_imp]
  have fold (u : Addr) :
      (∃ p : Fin G.letters × Row G, validRow G p.1 p.2 = true ∧
        tree u = p.1 ∧ (fun q a => (table.reply (u,q) a,table.flag (u,q) a)) = p.2) ↔
      validRow G (tree u) (fun q a => (table.reply (u,q) a,table.flag (u,q) a)) = true := by
    constructor
    · rintro ⟨⟨a,r⟩,h,rfl,rfl⟩
      exact h
    · exact fun h => ⟨(tree u,fun q a => (table.reply (u,q) a,table.flag (u,q) a)),h,rfl,rfl⟩
  simp only [validF,FO.eval_all,FO.eval_some,List.mem_filter,Listing.covers,true_and,FO.eval,
    letters,rows,Fin.cases_zero,fold,check]
  exact ⟨fun h p => h p.1 p.2,fun h u q => h (u,q)⟩

def implies {V : Type} (p q : MSO V n) := p.neg.disj q

@[simp] theorem implies_iff {V : Type} (p q : MSO V n) (t : Addr → Env V n) :
    (implies p q).eval t ↔ (p.eval t → q.eval t) := by
  simp [implies,MSO.eval,Classical.or_iff_not_imp_left]

def guard {x y : Nat} (D : MSO (Fin x) 0) : MSO (Names G x y) 0 :=
  Blocks.change D (Sum.elim (fun i => .inl (.inl i)) Fin.elim0)

def allows {x y : Nat} (R : MSO (Fin x ⊕ Fin y) 0) : MSO (Names G x y) 0 :=
  Blocks.change R (Sum.elim (Sum.elim (fun i => .inl (.inl i)) (fun j => .inl (.inr (.inl j)))) Fin.elim0)

def theta {x y : Nat} (joint : Four.Block x → Four.Block y → Fin G.letters)
    (D : MSO (Fin x) 0) (R : MSO (Fin x ⊕ Fin y) 0) (q : Fin G.states) : MSO (Names G x y) 0 :=
  implies (guard G D) ((allows G R).conj
    (implies ((encodingF G).compile.conj ((validF G (query G joint)).compile))
      (compiledPath (query G joint) q)))

def matrix {x y : Nat} (joint : Four.Block x → Four.Block y → Fin G.letters)
    (D : MSO (Fin x) 0) (R : MSO (Fin x ⊕ Fin y) 0) (q : Fin G.states) :
    Matrix (Names G x y) :=
  .conj (.plain (theta G joint D R q)) (.size (markBit G))


section Correct
variable {x y : Nat} (joint : Four.Block x → Four.Block y → Fin G.letters)
  (D : MSO (Fin x) 0) (R : MSO (Fin x ⊕ Fin y) 0) (q : Fin G.states)
  (t : Four.Sets x) (X : Four.Sets y) (U : Four.Sets (RowCount G)) (Z : Addr → Bool)

private def sets (u : Addr) : Names G x y → Bool :=
  Four.combine (t u) (X u) (U u) (fun _ => Z u)

private theorem sets_eq (z : Four.Sets 1) :
    sets G t X U (fun u => z u 0) = fun u => Four.combine (t u) (X u) (U u) (z u) := by
  funext u
  apply congrArg (Four.combine (t u) (X u) (U u))
  funext i
  exact congrArg (z u) (Subsingleton.elim _ _)

private abbrev tree (u : Addr) := joint (t u) (X u)
private abbrev wellFormed := ∀ u, ∃ i : (rowListing G).Id, U u i = true ∧ ∀ j, U u j = true → j = i

private theorem letter_iff (n : Nat) (ρ : Fin n → Addr) (i : Fin n) (a : Fin G.letters) :
    ((query G joint).letter i a).eval (sets G t X U Z) ρ ↔ tree G joint t X (ρ i) = a := by
  simp only [query,pickLetter,FO.eval_some,List.mem_filter,Listing.covers,true_and,decide_eq_true_eq,
    FO.eval,bits_iff,sets,Four.combine,Sum.elim_inl,Sum.elim_inr,tree]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl,rfl⟩
    exact h
  · exact fun h => ⟨(t (ρ i),X (ρ i)),h,rfl,rfl⟩

private theorem encoding_iff :
    (encodingF G).compile.eval (Formula.env ∘ sets G t X U Z) ↔ wellFormed G U := by
  rw [closedFO_iff]
  simp only [encodingF,FO.eval_all,exactlyOne_iff,FO.eval,Fin.cases_zero,
    rowBit,sets,Four.combine,Sum.elim_inr,Sum.elim_inl,wellFormed]

private def readTable (c : Addr → (rowListing G).Id) : G.Table :=
  ⟨fun p a => ((rowListing G).read (c p.1) p.2 a).1,
    fun p a => ((rowListing G).read (c p.1) p.2 a).2⟩

private theorem row_iff (c : Addr → (rowListing G).Id) (hc : ∀ u i, U u i = true ↔ i = c u)
    (n : Nat) (ρ : Fin n → Addr) (i : Fin n) (r : Row G) :
    ((query G joint).row i r).eval (sets G t X U Z) ρ ↔
      (fun q a => ((readTable G c).reply (ρ i,q) a,(readTable G c).flag (ρ i,q) a)) = r := by
  simp only [query,pickRow,FO.eval_some,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,
    FO.eval,sets,rowBit,Four.combine,Sum.elim_inr,Sum.elim_inl,hc,exists_eq_right]
  rfl

private theorem guard_iff :
    (guard G D).eval (Formula.env ∘ sets G t X U Z) ↔ D.eval (Formula.env ∘ t) := by
  rw [guard,Blocks.change_iff]
  apply iff_of_eq
  congr 1
  funext u i
  cases i with
  | inl v => rfl
  | inr i => exact Fin.elim0 i

private theorem allows_iff :
    (allows G R).eval (Formula.env ∘ sets G t X U Z) ↔
      R.eval (Formula.env ∘ fun u => Sum.elim (t u) (X u)) := by
  rw [allows,Blocks.change_iff]
  apply iff_of_eq
  congr 1
  funext u i
  cases i with
  | inl v => cases v <;> rfl
  | inr i => exact Fin.elim0 i

private theorem encode_table (T : G.Table) :
    ∃ U : Four.Sets (RowCount G), ∃ c : Addr → (rowListing G).Id,
      (∀ u i, U u i = true ↔ i = c u) ∧ readTable G c = T := by
  letI : DecidableEq (G.Move → G.Reply × Bool) := Listing.decFunc (.fin _)
  letI : DecidableEq (Row G) := Listing.decFunc (.fin _)
  let c (u : Addr) := (rowListing G).code (fun q a => (T.reply (u,q) a,T.flag (u,q) a))
  refine ⟨fun u i => decide (i = c u),c,fun _ _ => decide_eq_true_iff,?_⟩
  cases T
  simp [readTable,c]

private theorem matrix_at (b : Nat) :
    (matrix G joint D R q).eval b (sets G t X U Z) ↔
      (D.eval (Formula.env ∘ t) →
        R.eval (Formula.env ∘ fun u => Sum.elim (t u) (X u)) ∧
        ∀ c : Addr → (rowListing G).Id, (∀ u i, U u i = true ↔ i = c u) →
          Valid (tree G joint t X) (readTable G c) →
          ∃ (s : Addr → Fin G.states) (a : Addr → G.Move) (active : Addr → Bool),
            Annotation (tree G joint t X) (readTable G c) s a q (fun u => Z u = true)
              (fun u => active u = true)) ∧ AtMost (fun u => Z u = true) b := by
  simp only [matrix,Matrix.eval,theta,implies_iff,MSO.eval,guard_iff,allows_iff,markBit,sets,Four.combine,
    Sum.elim_inr,← Syntax.atMost_iff]
  change ((D.eval (Formula.env ∘ t) →
        R.eval (Formula.env ∘ fun u => Sum.elim (t u) (X u)) ∧
        (((encodingF G).compile.eval (Formula.env ∘ sets G t X U Z) ∧
          (validF G (query G joint)).compile.eval (Formula.env ∘ sets G t X U Z)) →
          (compiledPath (query G joint) q).eval (Formula.env ∘ sets G t X U Z))) ∧ _) ↔ _
  rw [encoding_iff,closedFO_iff]
  apply and_congr_left
  intro _
  apply imp_congr_right
  intro _
  apply and_congr_right
  intro _
  have rule (c : Addr → (rowListing G).Id) (hc : ∀ u i, U u i = true ↔ i = c u) :
      ((validF G (query G joint)).eval (sets G t X U Z) Fin.elim0 ↔
        Valid (tree G joint t X) (readTable G c)) ∧
      ((compiledPath (query G joint) q).eval (Formula.env ∘ sets G t X U Z) ↔
        ∃ (s : Addr → Fin G.states) (a : Addr → G.Move) (active : Addr → Bool),
          Annotation (tree G joint t X) (readTable G c) s a q (fun u => Z u = true) (fun u => active u = true)) :=
    ⟨validF_iff G _ _ _ _ (letter_iff G joint t X U Z) (row_iff G joint t X U Z c hc),
      compiledPath_iff _ _ _ _ Z (letter_iff G joint t X U Z) (row_iff G joint t X U Z c hc) (by intros; rfl) q⟩
  constructor
  · intro test c hc valid
    exact (rule c hc).2.mp (test ⟨fun u => ⟨c u,(hc u _).mpr rfl,fun j => (hc u j).mp⟩,
      (rule c hc).1.mpr valid⟩)
  · rintro test ⟨enc,valid⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice enc
    let h u i := Iff.intro ((hc u).2 i) (fun e => e.symm ▸ (hc u).1)
    exact (rule c h).2.mpr (test c h ((rule c h).1.mp valid))

private theorem annotation_small (tr : G.Tree) (T : G.Table) (b : Nat) :
    (∃ Z, PathWitness tr T ([],q) Z ∧ AtMost Z b) ↔
      ∃ (Z : Addr → Bool) (s : Addr → Fin G.states) (a : Addr → G.Move) (active : Addr → Bool),
        Annotation tr T s a q (fun u => Z u = true) (fun u => active u = true) ∧
          AtMost (fun u => Z u = true) b := by
  classical
  constructor
  · rintro ⟨Z,h,small⟩
    obtain ⟨s,a,active,Y,hY,sub⟩ := annotation_complete tr T h
    let m (u : Addr) := decide (Y u)
    let p (u : Addr) := decide (active u)
    obtain ⟨xs,len,cov⟩ := small
    exact ⟨m,s,a,p,by simpa only [m,p,decide_eq_true_eq] using hY,
      ⟨xs,len,fun u yes => cov u (sub u (of_decide_eq_true yes))⟩⟩
  · rintro ⟨Z,s,a,active,yes,small⟩
    exact ⟨_,annotation_sound tr T s a yes,small⟩

/-- The four blocks at the same cap, with a syntactic ordinary matrix
and one positive size atom. Inputs and decorations are tuples of sets. -/
theorem four_iff (b : Nat) :
    (∀ t : Four.Sets x, D.eval (Formula.env ∘ t) →
      ∃ X : Four.Sets y, R.eval (Formula.env ∘ fun u => Sum.elim (t u) (X u)) ∧
        Wins (tree G joint t X) b ([],q)) ↔
    (∀ t : Four.Sets x, ∃ X : Four.Sets y, ∀ U : Four.Sets (RowCount G), ∃ Z : Four.Sets 1,
      (matrix G joint D R q).eval b (fun u => Four.combine (t u) (X u) (U u) (Z u))) := by
  classical
  constructor
  · intro all t
    by_cases Dyes : D.eval (Formula.env ∘ t)
    · obtain ⟨X,Ryes,win⟩ := all t Dyes
      refine ⟨X,fun U => ?_⟩
      by_cases good : ∃ c : Addr → (rowListing G).Id,
          (∀ u i, U u i = true ↔ i = c u) ∧ Valid (tree G joint t X) (readTable G c)
      · obtain ⟨c,hc,valid⟩ := good
        obtain ⟨Y,witness,small⟩ := table_set_iff.mp win (readTable G c) valid
        obtain ⟨Z,s,a,active,annot,small⟩ := (annotation_small G q _ _ b).mp ⟨Y,path_iff.mp witness,small⟩
        refine ⟨fun u _ => Z u,(matrix_at G joint D R q t X U Z b).mpr
          ⟨fun _ => ⟨Ryes,fun c' h _ => ?_⟩,small⟩⟩
        have eq : c' = c := funext (fun u => (hc u _).mp ((h u _).mpr rfl))
        subst c'
        exact ⟨s,a,active,annot⟩
      · exact ⟨fun _ _ => false,(matrix_at G joint D R q t X U (fun _ => false) b).mpr
          ⟨fun _ => ⟨Ryes,fun c hc hv => (good ⟨c,hc,hv⟩).elim⟩,[],Nat.zero_le _,by simp⟩⟩
    · exact ⟨fun _ _ => false,fun U => ⟨fun _ _ => false,
        (matrix_at G joint D R q t _ U (fun _ => false) b).mpr
          ⟨fun h => (Dyes h).elim,[],Nat.zero_le _,by simp⟩⟩⟩
  · intro all t Dyes
    obtain ⟨X,answers⟩ := all t
    obtain ⟨Z,yes⟩ := answers (fun _ _ => false)
    have h := (matrix_at G joint D R q t X (fun _ _ => false) (fun u => Z u 0) b).mp
      (by rwa [sets_eq])
    refine ⟨X,(h.1 Dyes).1,table_set_iff.mpr ?_⟩
    intro T valid
    obtain ⟨U,c,hc,rfl⟩ := encode_table G T
    obtain ⟨W,result⟩ := answers U
    have answer := (matrix_at G joint D R q t X U (fun u => W u 0) b).mp
      (by rwa [sets_eq])
    obtain ⟨s,a,active,ann⟩ := (answer.1 Dyes).2 c hc valid
    exact ⟨_,path_iff.mpr (annotation_sound _ _ s a ann),answer.2⟩

end Correct
end Cost.Generic
