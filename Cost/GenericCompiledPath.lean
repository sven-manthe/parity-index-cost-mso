import Cost.GenericBinding

/-! Binding the path annotation inside the ordinary formula leaves
only the input, common instructions, response rows and counted set. -/
namespace Cost.Generic
open Index Index.Factor
open Cost.Syntax
open Cost.Game

variable (G : Game)

def instructions : Listing (Instructions G) :=
  (Listing.fin G.states).prod (Listing.fin G.moves)

structure Queries (V : Type) where
  letter : ∀ {n}, Fin n → Fin G.letters → FO V n
  row : ∀ {n}, Fin n → Row G → FO V n
  mark : ∀ {n}, Fin n → FO V n

def truth {V : Type} {n : Nat} (b : Bool) : FO V n :=
  if b then .neg .bot else .bot

@[simp] theorem truth_iff {V : Type} {n : Nat} (b : Bool) (t : Addr → V → Bool) (ρ : Fin n → Addr) :
    (truth b).eval t ρ ↔ b = true := by cases b <;> simp [truth,FO.eval]

theorem closedFO_iff {V : Type} (p : FO V 0) (t : Addr → V → Bool) :
    p.compile.eval (Formula.env ∘ t) ↔ p.eval t Fin.elim0 := by
  have eq : Formula.env ∘ t = FO.singleEnv t Fin.elim0 := by
    funext u i
    cases i with
    | inl v => rfl
    | inr i => exact Fin.elim0 i
  rw [eq,FO.compile_iff]

def exactlyOne {V A : Type} [DecidableEq A] (ls : Listing A) (f : A → FO V n) : FO V n :=
  FO.some ls.elems (fun i => (f i).conj
    (FO.every ls.elems (fun j => (f j).implies (truth (decide (j = i))))))

theorem exactlyOne_iff {V A : Type} [DecidableEq A] (ls : Listing A) (f : A → FO V n)
    (t : Addr → V → Bool) (ρ : Fin n → Addr) :
    (exactlyOne ls f).eval t ρ ↔ ∃ i, (f i).eval t ρ ∧ ∀ j, (f j).eval t ρ → j = i := by
  simp [exactlyOne,FO.eval,ls.covers]

variable {G} {V : Type}

abbrev Width := (instructions G).elems.length + 1

def annotationGuard : FO (V ⊕ Fin (Width (G := G))) 0 :=
  FO.all (exactlyOne (Listing.fin ((instructions G).elems.length))
    (fun i => .member 0 (.inr i.succ)))

def pathQueries (R : Queries G V) (n : Nat) (i : Fin n) :
    Name G → FO (V ⊕ Fin (Width (G := G))) n
  | .input a => (R.letter i a).rename .inl
  | .row r => (R.row i r).rename .inl
  | .instruction v => FO.some ((Listing.fin (instructions G).elems.length).elems.filter
      (fun j => decide ((instructions G).read j = v))) (fun j => .member i (.inr j.succ))
  | .active => .member i (.inr 0)
  | .mark => (R.mark i).rename .inl

def compiledPath (R : Queries G V) (q : Fin G.states) : MSO V 0 :=
  Bind.close _ ((annotationGuard (G := G)).conj ((pathF q).substitute (pathQueries R))).compile

private def Augment (t : Addr → V → Bool) (X : Addr → Fin (Width (G := G)) → Bool) :=
  fun u => Sum.elim (t u) (X u)

variable (R : Queries G V) (t : Addr → V → Bool) (tree : G.Tree) (table : G.Table) (Z : Addr → Bool)
  (letters : ∀ n (ρ : Fin n → Addr) i a, (R.letter i a).eval t ρ ↔ tree (ρ i) = a)
  (rows : ∀ n (ρ : Fin n → Addr) i r, (R.row i r).eval t ρ ↔
    (fun q a => (table.reply (ρ i,q) a,table.flag (ρ i,q) a)) = r)
  (mark : ∀ n (ρ : Fin n → Addr) i, (R.mark i).eval t ρ ↔ Z (ρ i) = true)

private theorem guard_iff (X : Addr → Fin (Width (G := G)) → Bool) :
    (annotationGuard (G := G)).eval (Augment t X) Fin.elim0 ↔
      ∀ u, ∃ i : (instructions G).Id, X u i.succ = true ∧ ∀ j, X u j.succ = true → j = i := by
  simp only [annotationGuard,FO.eval_all,exactlyOne_iff,FO.eval,Fin.cases_zero,Augment,Sum.elim_inr]

include letters rows mark in
private theorem substituted_iff (X : Addr → Fin (Width (G := G)) → Bool)
    (c : Addr → (instructions G).Id)
    (h : ∀ u i, X u i.succ = true ↔ i = c u) (q : Fin G.states) :
    ((pathF q).substitute (pathQueries R)).eval (Augment t X) Fin.elim0 ↔
      Annotation tree table (fun u => ((instructions G).read (c u)).1)
        (fun u => ((instructions G).read (c u)).2) q (fun u => Z u = true) (fun u => X u 0 = true) := by
  let L := readLocal G tree table (fun u => ((instructions G).read (c u)).1)
    (fun u => ((instructions G).read (c u)).2)
  have ex (n : Nat) (ρ : Fin n → Addr) (i : Fin n) (v : Name G) :
      (pathQueries R n i v).eval (Augment t X) ρ ↔ labels G L (fun u => X u 0) Z (ρ i) v = true := by
    cases v with
    | input a =>
      simp only [pathQueries,FO.rename_iff,Augment,Sum.elim_inl,labels,decide_eq_true_eq]
      exact letters n ρ i a
    | row r =>
      simp only [pathQueries,FO.rename_iff,Augment,Sum.elim_inl,labels,decide_eq_true_eq]
      exact rows n ρ i r
    | instruction v =>
      simp only [pathQueries,FO.eval_some,List.mem_filter,(Listing.fin (instructions G).elems.length).covers,true_and,FO.eval,Augment,
        Sum.elim_inr,h,exists_eq_right,decide_eq_true_eq,labels]
      change _ ↔ (instructions G).read (c (ρ i)) = v
      rfl
    | active => exact Iff.rfl
    | mark =>
      simpa only [pathQueries,FO.rename_iff,Augment,Sum.elim_inl,labels] using mark n ρ i
  exact (FO.substitute_iff _ _ _ ex _ _).trans (pathF_iff ..)

include letters rows mark in
theorem compiledPath_iff (q : Fin G.states) :
    (compiledPath R q).eval (Formula.env ∘ t) ↔
      ∃ (state : Addr → Fin G.states) (move : Addr → G.Move) (active : Addr → Bool),
        Annotation tree table state move q (fun u => Z u = true) (fun u => active u = true) := by
  rw [compiledPath,Bind.close_iff]
  simp only [closedFO_iff,FO.eval]
  constructor
  · rintro ⟨X,guard,test⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice ((guard_iff t X).mp guard)
    let h u i := Iff.intro ((hc u).2 i) (fun e => e.symm ▸ (hc u).1)
    exact ⟨_,_,fun u => X u 0,(substituted_iff R t tree table Z letters rows mark X c h q).mp test⟩
  · rintro ⟨state,move,active,valid⟩
    let c u := (instructions G).code (state u,move u)
    let X (u : Addr) : Fin (Width (G := G)) → Bool := Fin.cases (active u) (fun i => decide (i = c u))
    have hx (u i) : X u i.succ = true ↔ i = c u := decide_eq_true_iff
    refine ⟨X,(guard_iff t X).mpr (fun u => ⟨c u,(hx u _).mpr rfl,fun j h => (hx u j).mp h⟩),
      (substituted_iff R t tree table Z letters rows mark X c hx q).mpr ?_⟩
    simpa only [X,Fin.cases_zero,c,Listing.read_code] using valid

end Cost.Generic
