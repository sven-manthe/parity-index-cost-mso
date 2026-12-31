import Cost.MachineRoutes
import Cost.Width

/-! A binary input carries exactly the data on live rows, up to each
row's end. No test may distinguish different completions of the
remaining fields. This includes the comparison with the previous
selected digit and the common instruction at every slot. -/
namespace Cost.Machine.Shape
open Row Row.Binary

variable {α : Type} {T U : Tree (α × Bool)} {a b : Addr → Bool} {r : Addr}
  {p h : Nat} {e : Mark} {X : Deco}

def Same (T U : Tree (α × Bool)) :=
  ∃ a b, encode T a = encode U b

theorem Same.symm (eq : Same T U) : Same U T := by
  obtain ⟨a,b,t⟩ := eq
  exact ⟨b,a,t.symm⟩

theorem Same.live (eq : Same T U) (l : Live T r) : Live U r := by
  obtain ⟨a,b,t⟩ := eq
  induction l with
  | root => exact .root
  | @next r e l v ns ih =>
    have inside : e.slot < U.len r := by
      apply (inside_iff (restart := b) (address_row ih)).mp
      rw [← t]
      exact (inside_iff (address_row l)).mpr v.1
    have mark := (mark_iff (restart := a) (address_row l) v.1).mpr ⟨v,ns⟩
    rw [t] at mark
    obtain ⟨valid,notStop⟩ := (mark_iff (address_row ih) inside).mp mark
    exact .next ih valid notStop

theorem Same.len (eq : Same T U) (l : Live T r) : T.len r = U.len r := by
  have lu := eq.live l
  obtain ⟨a,b,t⟩ := eq
  have size (h : Nat) : h < T.len r ↔ h < U.len r := by
    rw [← inside_iff (restart := a) (address_row l),
        ← inside_iff (restart := b) (address_row lu),t]
  have := size (T.len r)
  have := size (U.len r)
  omega

theorem Same.cell (eq : Same T U) (l : Live T r) (inside : h < T.len r) :
    T.flag r h = U.flag r h ∧ T.bot r h = U.bot r h ∧ T.top r h = U.top r h := by
  have lt := inside
  rw [eq.len l] at lt
  have lu := eq.live l
  obtain ⟨a,b,t⟩ := eq
  have same := congrFun t (along (rowAt r) h)
  simpa [encode,cell_at (address_row l) h (Nat.le_of_lt inside),
    cell_at (address_row lu) h (Nat.le_of_lt lt),emit,inside,lt] using same

theorem Same.valid (eq : Same T U) (l : Live T r) (v : Valid T r e) :
    Valid U r e := ⟨by rw [← eq.len l]; exact v.1,v.2⟩

theorem Same.stop (eq : Same T U) (l : Live T r) (v : Valid T r e) :
    T.stop r e ↔ U.stop r e := by
  have lu := eq.live l
  have vu := eq.valid l v
  obtain ⟨a,b,t⟩ := eq
  have same := congrFun t (markAt (rowAt r) e)
  rw [encode,encode,address_mark (address_row l) v,address_mark (address_row lu) vu,
    emit,emit] at same
  have stop := (Symbol.mark.inj same).2.2
  simpa using Bool.eq_iff_iff.mp stop

theorem Same.node (eq : Same T U) (u : Address) : Binary.node T u = Binary.node U u := by
  induction u using snoc_induction with
  | root => rfl
  | child u d ih =>
    rw [child_eq,child_eq,← ih]
    have ok := reached T u
    generalize Binary.node T u = n at *
    cases n with
    | cell r h => simp [child,eq.len ok.1]
    | mark r e =>
      have iff := eq.stop ok.1 ok.2
      by_cases st : T.stop r e
      · cases d <;> simp [child,st,iff.mp st]
      · cases d <;> simp [child,st,mt iff.mpr st]
    | _ => cases d <;> rfl

theorem Same.effective (eq : Same T U) (l : Live T r) (v : Valid T r e) (d : Nat)
    (eff : Effective T r e d) : Effective U r e d := by
  unfold Effective at *
  split at eff
  · rename_i yes
    rw [ite_eq_left yes]
    refine ⟨eff.1,?_,fun i hi f => eff.2.2 i hi ?_⟩
    · rcases eff.2.1 with h|⟨lt,f,k⟩
      · exact .inl h
      · exact .inr ⟨lt,((eq.cell l (Nat.lt_trans lt v.1)).1.symm.trans f),k⟩
    · exact (eq.cell l (Nat.lt_trans hi v.1)).1.trans f
  · rename_i no
    rw [ite_eq_right no]
    exact eff

theorem Same.legal (eq : Same T U) (good : Legal T X) : Legal U X := by
  intro r lu p e test
  have l := eq.symm.live lu
  obtain ⟨late,v,d,eff,big⟩ := good _ l _ _ test
  exact ⟨late,eq.valid l v,d,eq.effective l v d eff,big⟩

theorem Same.mismatch (eq : Same T U) (legal : Legal T X)
    (l : Live T r) (inside : p < T.len r) (mis : Mismatch T X r p) :
    Mismatch U X r p := by
  obtain ⟨s,q,e,rfl,test,ne⟩ := mis
  have ls := (Live.uncons l).1
  obtain ⟨lt,v,_⟩ := legal _ ls _ _ test
  rw [(eq.cell ls (Nat.lt_trans lt v.1)).2.2,(eq.cell l inside).2.1] at ne
  exact ⟨s,q,e,rfl,test,ne⟩

theorem Same.exceptional (eq : Same T U) (legal : Legal T X)
    (l : Live T r) (test : X r = .test p e) (exc : Exc T X r p e) :
    Exc U X r p e := by
  obtain ⟨lt,v,_⟩ := legal _ l _ _ test
  rcases exc with mis | ⟨yes,eff⟩
  · exact .inl (eq.mismatch legal l (Nat.lt_trans lt v.1) mis)
  · exact .inr ⟨yes,eq.effective l v _ eff⟩

theorem Same.label (eq : Same T U) (legal : Legal T X) (u : Address) :
    Binary.label T X u = Binary.label U X u := by
  rw [Binary.label,Binary.label,← eq.node]
  have ok := reached T u
  generalize Binary.node T u = n at *
  cases n with
  | cell r h =>
    obtain ⟨l,_⟩ := ok
    cases t : X r with
    | length => simp [letter,t,eq.len l]
    | test p e =>
      have exc : Exc T X r p e = Exc U X r p e :=
        propext ⟨eq.exceptional legal l t,
          eq.symm.exceptional (eq.legal legal) (eq.live l) t⟩
      simp only [letter,t,eq.len l]
      by_cases same : h = p
      · subst h
        by_cases yes : Exc T X r p e
        · simp [yes,exc ▸ yes]
        · have no : ¬ Exc U X r p e := by rw [← exc]; exact yes
          simp [yes,no]
      · simp [same]
  | _ => rfl

theorem Same.win (eq : Same T U) (guard : Guard T) {b : Nat} (win : H T b) : H U b := by
  intro _
  obtain ⟨X,l,w⟩ := win guard
  refine ⟨X,eq.legal l,?_⟩
  rw [joint,← funext (eq.label l)]
  exact w

end Cost.Machine.Shape
