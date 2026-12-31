import Cost.MachineLocalExtract
import Cost.GuardClean

/-! Local witness for failure of the branch condition. A ray and
a guessed suffix are chosen before the universal suffix challenge. -/
namespace Cost.Machine.Shape.Five
open Index Index.Round Index.Factor Row.Binary
open Cost.Projection.Guard

abbrev Bits := Address → Bool
abbrev Branch := Address → Bool × Bool × Bool

def Path (B : Branch) :=
  (B []).1 = true ∧ ∀ u d, (B (u ++ [d])).1 = true ↔ (B u).1 = true ∧ d = (B u).2.1

def Suffix (B : Branch) (w : Bits) :=
  (∃ u, w u = true) ∧ ∀ u, w u = true →
    (B u).1 = true ∧ w (u ++ [(B u).2.1]) = true

variable {α : Type} (t : Full α)

def Failure (B : Branch) (W : Bits) :=
  let tail := fun u => (B u).2.2
  Path B ∧
  ((Suffix B tail ∧ ∀ u, tail u = true → barred (t u) = false) ∨
    (Suffix B W → ∃ u, W u = true ∧ unitYes (t u) = true))

variable {t} {B : Branch} {δ : Nat → Bool}

structure Represents (B : Branch) (δ : Nat → Bool) : Prop where
  onPath : ∀ u, (B u).1 = true ↔ Odd.pref δ u.length = u
  dir : ∀ i, δ i = (B (Odd.pref δ i)).2.1

theorem path_iff : Path B ↔ ∃ δ, Represents B δ := by
  constructor
  · intro h
    let P : Answer.Annotation game :=
      fun u => ((B u).1,(B u).2.1,⟨start.2,move false,.work,false⟩)
    obtain ⟨δ,_,dir,eq⟩ := Answer.ray (P := P) h
    exact ⟨δ,eq,dir⟩
  · rintro ⟨δ,h⟩
    refine ⟨(h.onPath _).mpr rfl,fun u d => ?_⟩
    rw [h.onPath,h.onPath,Answer.snoc]
    apply and_congr_right
    intro eq
    rw [h.dir,eq]

def cut (δ : Nat → Bool) (n : Nat) (u : Address) : Bool :=
  decide (Odd.pref δ u.length = u ∧ n ≤ u.length)

theorem cut_suffix (h : Represents B δ) (n : Nat) : Suffix B (cut δ n) := by
  refine ⟨⟨Odd.pref δ n,by simp [cut]⟩,fun u yes => ?_⟩
  obtain ⟨onPath,le⟩ := of_decide_eq_true yes
  have dir := h.dir u.length
  rw [onPath] at dir
  exact ⟨(h.onPath _).mpr onPath,decide_eq_true
    ⟨(Answer.snoc ..).mpr ⟨onPath,dir.symm⟩,by simp; omega⟩⟩

theorem suffix_tail (h : Represents B δ) {w : Bits} (suffix : Suffix B w) :
    Eventually (fun i => w (Odd.pref δ i) = true) := by
  obtain ⟨⟨u,yes⟩,step⟩ := suffix
  refine ⟨u.length,fun i hi => ?_⟩
  dsimp only
  induction hi with
  | refl => rw [(h.onPath u).mp (step u yes).1]; exact yes
  | @step i _ ih => rw [Odd.pref_succ,h.dir]; exact (step _ ih).2

def branch (δ : Nat → Bool) (n : Nat) : Branch :=
  fun u => (decide (Odd.pref δ u.length = u),δ u.length,cut δ n u)

theorem represents (δ : Nat → Bool) (n : Nat) : Represents (branch δ n) δ :=
  ⟨fun _ => decide_eq_true_iff,fun i => by simp [branch]⟩

theorem outside (bad : ¬ ∀ δ, Clean t δ) : ∃ B, ∀ W, Failure t B W := by
  obtain ⟨δ,fail⟩ := Classical.not_forall.mp bad
  by_cases frequent : Often (fun i => barred (t (Odd.pref δ i)) = true)
  · refine ⟨branch δ 0,fun W =>
      ⟨path_iff.mpr ⟨δ,represents ..⟩,.inr fun suffix => ?_⟩⟩
    obtain ⟨n,selected⟩ := suffix_tail (represents δ 0) suffix
    apply Classical.byContradiction
    intro never
    refine fail ⟨frequent,n,fun i hi => ?_⟩
    dsimp only
    cases eq : unitYes (t (Odd.pref δ i)) with
    | false => rfl
    | true => exact False.elim (never ⟨_,selected i hi,eq⟩)
  · obtain ⟨n,no⟩ := Classical.not_forall.mp frequent
    refine ⟨branch δ n,fun _ => ⟨path_iff.mpr ⟨δ,represents ..⟩,
      .inl ⟨cut_suffix (represents δ n) n,fun u yes => ?_⟩⟩⟩
    obtain ⟨eq,le⟩ := of_decide_eq_true yes
    cases val : barred (t u) with
    | false => rfl
    | true => exact False.elim (no ⟨_,le,by dsimp only; rw [eq]; exact val⟩)

theorem challenge [Inhabited α] (gd : RawGuard t) (B : Branch) : ∃ W, ¬ Failure t B W := by
  by_cases path : Path B
  · obtain ⟨δ,h⟩ := path_iff.mp path
    obtain ⟨bars,n,units⟩ := (path_guard t).mp gd |>.2 δ
    refine ⟨cut δ n,fun fail => ?_⟩
    rcases fail.2 with ⟨suffix,no⟩|yes
    · obtain ⟨i,marked⟩ := suffix_tail h suffix
      obtain ⟨j,le,bar⟩ := bars i
      exact Bool.false_ne_true ((no _ (marked j le)).symm.trans bar)
    · obtain ⟨u,hit,unit⟩ := yes (cut_suffix h n)
      obtain ⟨eq,le⟩ := of_decide_eq_true hit
      have no := units _ le
      dsimp only at no
      rw [eq] at no
      exact Bool.false_ne_true (no.symm.trans unit)
  · exact ⟨fun _ => false,fun fail => path fail.1⟩

end Cost.Machine.Shape.Five
