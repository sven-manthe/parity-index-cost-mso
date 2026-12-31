import Cost.SepTracks
import Cost.SepBlocks

/-! Section 2 in scoped Cost-MSO. The last universal block consists
of just one set, used by exactly one positive size atom. -/
namespace Cost.Sep
open Index Index.Factor Cost.Syntax Cost.Generic

variable (G : Index.Factor.Game) (X : Aut G.letters) (q : Fin G.states)

abbrev arity := 0 + G.letters + count G + 1

def ordinary (p : MSO (Vars G) 0) : Formula Empty (arity G) :=
  .plain (Blocks.change p (Sum.elim (fun v => .inr (Coordinates.coord v)) Fin.elim0))

def body : Formula Empty (arity G) :=
  .disj (ordinary G (domain G X).neg)
    (.conj (ordinary G (run G q))
      (.disj (ordinary G (bad G).neg) (.size (.inr (Coordinates.coord (startBit G))))))

def sentence : Formula.Closed :=
  Blocks.wrap false G.letters (Blocks.wrap true (count G) (Blocks.wrap false 1 (body G X q)))

theorem sentence_order : Blocks.InOrder [false,true,false] (sentence G X q) :=
  ⟨G.letters,_,rfl,count G,_,rfl,1,_,rfl,rfl⟩

def names := Blocks.naming G.letters (count G) 1 0

private theorem ordinary_iff (p : MSO (Vars G) 0) (b : Nat) (s : Addr → Vars G → Bool) :
    (ordinary G p).eval b (fun u => s u ∘ names G) ↔ p.eval (Formula.env ∘ s) := by
  rw [ordinary,Formula.eval,Blocks.change_iff]
  apply iff_of_eq
  congr 1
  funext u i
  cases i with
  | inl v => exact congrArg (s u) (Coordinates.naming_coord v)
  | inr i => exact Fin.elim0 i

def Test (T : Four.Sets G.letters) (D : Four.Sets (count G)) (U : Four.Sets 1) (b : Nat) :=
  let env := Formula.env ∘ tracks G T D U
  ((∃ t, InputCode (G := G) T t ∧ X.accepts t) →
    (run G q).eval env ∧ ((bad G).eval env → AtMost (fun u => U u 0 = true) b))

private theorem body_iff (b : Nat) (T : Four.Sets G.letters) (D : Four.Sets (count G))
    (U : Four.Sets 1) :
    (body G X q).eval b (fun u => tracks G T D U u ∘ names G) ↔ Test G X q T D U b := by
  rw [body,Formula.eval,ordinary_iff,MSO.eval,domain_iff,Formula.eval,ordinary_iff,
    Formula.eval,ordinary_iff,MSO.eval,Formula.eval]
  simp only [Test,Function.comp_apply,names,atMost_iff,
    Classical.or_iff_not_imp_left,Classical.not_not]
  rfl

theorem tracks_iff (b : Nat) :
    (sentence G X q).eval b Formula.blank ↔ ∀ T, ∃ D, ∀ U, Test G X q T D U b := by
  simp only [sentence,Blocks.every_iff,Blocks.some_iff]
  apply forall_congr'
  intro T
  apply exists_congr
  intro D
  apply forall_congr'
  intro U
  rw [← body_iff]
  let s := tracks G T D U
  have e : (fun u => s u ∘ (Blocks.nil : Var Empty 0 → Vars G)) = Formula.blank := by
    funext u i
    cases i with
    | inl i => exact Empty.elim i
    | inr i => exact Fin.elim0 i
  change _ ↔ (body G X q).eval b (fun u => s u ∘ names G)
  rw [names,Blocks.naming,Blocks.append_spec,Blocks.append_spec,Blocks.append_spec,
    Blocks.append_spec,e]
  rfl

private theorem valid_iff {t : Tree G} {T : Four.Sets G.letters}
    (ht : InputCode (G := G) T t) (hx : X.accepts t) (b : Nat) :
    (∃ D, ∀ U, Test G X q T D U b) ↔ ∃ L, Labeling.Valid t q b L := by
  constructor
  · rintro ⟨D,h⟩
    have d : ∃ t, InputCode (G := G) T t ∧ X.accepts t := ⟨t,ht,hx⟩
    let Z : Four.Sets 1 := fun _ _ => false
    have r := (h Z d).1
    have guard := r.1
    rw [closedFO_iff,labelGuard_iff] at guard
    obtain ⟨L,hL⟩ := guard
    obtain ⟨loc,par⟩ := (run_iff Z ht hL q).mp r
    refine ⟨L,(loc []).1 rfl,fun u => (loc u).2.1,fun u i => ((loc u).2.2 i).1,
      fun u i => ((loc u).2.2 i).2,(safe_iff t L b).mpr ?_,par⟩
    intro U badU
    let W : Four.Sets 1 := fun u _ => U u
    exact (h W d).2 ((bad_iff W ht hL).mpr badU)
  · rintro ⟨L,v⟩
    obtain ⟨D,hL⟩ := encode L
    refine ⟨D,fun U _ => ⟨(run_iff U ht hL q).mpr ⟨?_,v.accepts⟩,
      fun badU => (safe_iff t L b).mp v.safe _ ((bad_iff U ht hL).mp badU)⟩⟩
    exact fun u => ⟨fun eq => eq.symm ▸ v.root,v.enabledAt u,
      fun d => ⟨v.listedAt u d,v.next u d⟩⟩

/-- At every cap, including zero. Only inputs in X need binary replies. -/
theorem sentence_iff (bin : ∀ t, X.accepts t → Binary (G := G) t) (b : Nat) :
    (sentence G X q).eval b Formula.blank ↔
      ∀ t, X.accepts t → EveWins (G := G) t ([],q) b := by
  rw [tracks_iff]
  constructor
  · intro h t hx
    let T : Four.Sets G.letters := fun u i => decide (t u = i)
    have ht : InputCode (G := G) T t := fun _ _ => decide_eq_true_iff
    obtain ⟨L,v⟩ := (valid_iff G X q ht hx b).mp (h T)
    exact Labeling.wins (bin t hx) v
  · intro h T
    by_cases domain : ∃ t, InputCode (G := G) T t ∧ X.accepts t
    · obtain ⟨t,ht,hx⟩ := domain
      exact (valid_iff G X q ht hx b).mpr (Labeling.of_win (bin t hx) (h t hx))
    · exact ⟨fun _ _ => false,fun _ d => (domain d).elim⟩

end Cost.Sep
