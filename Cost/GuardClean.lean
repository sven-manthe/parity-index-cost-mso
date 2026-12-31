import Cost.GuardRound

namespace Cost.Projection.Guard
open Index.Round Index.Factor
open Cost.Machine.Shape Cost.Row Cost.Row.Binary

variable {α : Type} {t : Full α} {T : Tree (α × Bool)} {restart : Row.Addr → Bool}
  {δ : Nat → Bool} {u : Address}

theorem finite_chains (ok : structural.Accepts t)
    (clean : ∀ δ, Clean t δ) : Chains t := by
  intro u b row
  apply Classical.byContradiction
  intro no
  have inv (n) : (∃ i j, phase t (along u n) = .cell i j) ∧ IsCell t (along u n) := by
    induction n with
    | zero =>
      have start : ∃ c, phase t u = .row c := by
        have h : good (phase t u) (t u) = true := ok u
        rw [row] at h
        cases e : phase t u <;> simp [e,good] at h ⊢
      obtain ⟨c,eq⟩ := start
      have side : phase t (along u 0) = .cell true true := by
        rw [along_zero,advance_phase,eq,row]; rfl
      refine ⟨⟨_,_,side⟩,?_⟩
      have h : good (phase t (along u 0)) (t (along u 0)) = true := ok _
      rw [side] at h
      cases e : t (along u 0) <;> simp [e,good,IsCell] at h ⊢
    | succ n ih =>
      obtain ⟨⟨i,j,prev⟩,b,f,a,cell⟩ := ih
      have side : phase t (along u (n+1)) = .cell false (j && f) := by
        rw [along_succ,advance_phase,prev,cell]; rfl
      refine ⟨⟨_,_,side⟩,?_⟩
      have h : good (phase t (along u (n+1))) (t (along u (n+1))) = true := ok _
      rw [side] at h
      cases e : t (along u (n+1)) <;> simp [e,good,IsCell] at h ⊢
      exact no ⟨_,e⟩
  obtain ⟨δ,onR⟩ := nested (along u) (fun i => ⟨false,[],along_succ u i⟩)
  obtain ⟨i,hi,yes⟩ := (clean δ).1 (u.length+1)
  let k := i-(u.length+1)
  have eq : i = (along u k).length := by simp [along,k]; omega
  obtain ⟨_,_,_,cell⟩ := (inv k).2
  rw [eq,onR k,cell] at yes
  contradiction

theorem encoded_clean (ok : RawGuard (encode T restart)) (δ : Nat → Bool) :
    Clean (encode T restart) δ := by
  by_cases live : LiveRay T δ
  · obtain ⟨U,E,R,onR⟩ := live.route restart
    constructor
    · intro n
      obtain ⟨i,hi,row⟩ := ok.2.2.2 U E R n
      exact ⟨(U i).length,Nat.le_trans hi (long R i),by dsimp only; rw [onR i,row]; rfl⟩
    · obtain ⟨m,hm⟩ := ok.2.2.1 U E R
      refine ⟨(U m).length,?_⟩
      intro n large
      obtain ⟨i,hi,lo,lt⟩ := cover R large
      exact Bool.eq_false_iff.mpr (fun yes => hm i hi ((inspect R onR lo lt).2 yes))
  simp [LiveRay] at live
  obtain ⟨u,onU,pad⟩ := live
  have tail (i) (hi : u.length ≤ i) : node T (Odd.pref δ i) = .pad := by
    induction hi with
    | refl => rw [onU,pad]
    | step _ ih => rw [Odd.pref_succ,child_eq,ih]; rfl
  exact ⟨fun n => ⟨n+u.length,by omega,by dsimp only; rw [encode,tail _ (by omega)]; rfl⟩,
    u.length,fun i hi => by dsimp only; rw [encode,tail i hi]; rfl⟩

theorem unit_eq (x : Symbol α) : unitYes x = true ↔ x = .mark true true false := by
  cases x with
  | mark a b c => cases a <;> cases b <;> cases c <;> simp [unitYes]
  | _ => simp [unitYes]

theorem encoded_guard (st : structural.Accepts (encode T restart))
    (clean : ∀ δ, Clean (encode T restart) δ) : RawGuard (encode T restart) := by
  refine ⟨st,encode_chains T restart,?_,?_⟩
  · intro U E R
    obtain ⟨δ,onR⟩ := through R
    obtain ⟨n,tail⟩ := (clean δ).2
    refine ⟨n,fun i hi yes => ?_⟩
    have big := long R i
    have h := tail (markAt (U i) (E i)).length (by rw [markLen]; omega)
    have onM := onR (i+1)
    rw [R.path] at onM
    dsimp only at h
    rw [onM.cut,yes] at h
    contradiction
  · intro U E R n
    obtain ⟨δ,onR⟩ := through R
    obtain ⟨j,hj,bar⟩ := (clean δ).1 (U n).length
    obtain ⟨i,hi,lo,lt⟩ := cover R hj
    exact ⟨i,hi,(inspect R onR lo lt).1 bar⟩

theorem path_guard [Inhabited α] (t : Full α) :
    RawGuard t ↔ structural.Accepts t ∧ ∀ δ, Clean t δ := by
  constructor
  · intro h
    obtain ⟨T,restart,_,rfl⟩ := (structural_iff t).mp ⟨h.1,h.2.1⟩
    exact ⟨h.1,encoded_clean h⟩
  · rintro ⟨ok,clean⟩
    obtain ⟨T,restart,_,rfl⟩ := (structural_iff t).mp ⟨ok,finite_chains ok clean⟩
    exact encoded_guard ok clean

end Cost.Projection.Guard
