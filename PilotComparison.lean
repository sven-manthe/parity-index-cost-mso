import PilotBounds
import PilotObserverSize
import PilotSmall
import PilotMember
import PilotGraphs

/-! Finite inclusion and disjointness tests. The negative side of an
inclusion only requires a bound on the size of its complement. -/
namespace Pilot.Finite
open Index
open scoped Classical
variable {X : Type 1} {e : X → Store} {n : Nat} {l : X → Nat}
    {A B : ∀ x, Table (l x)}

def Judges (e : X → Store) (n : Nat) (P : X → Prop) :=
  Tests e n (fun x => decide (P x))

theorem judge {F : X → Bool} (h : Tests e n F) {P : X → Prop}
    (iff : ∀ x, F x = true ↔ P x) : Judges e n P := by
  apply Builds.congr h
  intro x
  exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr ((iff x).trans decide_eq_true_iff.symm))

theorem Judges.congr {P Q : X → Prop} (h : Judges e n P) (iff : ∀ x, P x ↔ Q x) :
    Judges e n Q :=
  judge h (fun x => decide_eq_true_iff.trans (iff x))

theorem Judges.and {P Q : X → Prop} (h : Judges e n P) (k : Judges e n Q) :
    Judges e n (fun x => P x ∧ Q x) :=
  judge (Tests.both h k) (by intro x; simp)

theorem alphabet (ta : Builds e n (fun x => table (A x))) : Builds e n l :=
  ta.head.congr (by intro; simp only [table,head,select_pair])

theorem countStates (ta : Builds e n (fun x => table (A x))) :
    Builds e n (fun x => (A x).states) :=
  ta.tail.head.congr (by intro; simp only [table,head,tail,select_pair])

private theorem small_entry (xs : List Nat) (j : Nat) (h : j ∈ xs) : j ≤ pack xs := by
  induction xs with
  | nil => simp at h
  | cons i xs ih =>
    rw [pack]
    have p := pair_bounds (i+1) (pack xs)
    rcases List.mem_cons.mp h with rfl|a
    · omega
    · exact Nat.le_trans (ih a) (Nat.le_of_lt p.2)

theorem color_bound {l : Nat} (T : Table l) (q : Fin T.states) :
    T.read.priority q ≤ table T := by
  have sm : T.read.priority q ≤ pack T.priority.toList := by
    apply small_entry
    exact List.mem_iff_getElem.mpr ⟨q.val,by simp,by rw [Vector.getElem_toList]; rfl⟩
  unfold table
  exact Nat.le_trans sm (Nat.le_of_lt (Nat.lt_trans (pair_bounds _ _).1
    (Nat.lt_trans (pair_bounds _ _).2 (Nat.lt_trans (pair_bounds _ _).2 (pair_bounds _ _).2))))

theorem bound_builds {p q : X → Nat} (u : Builds e n l) (v : Builds e n p)
    (w : Builds e n q) : Builds e n (fun x => bound (l x) (p x) (q x)) := by
  have a := v.mul w
  have b := (constant 2).pow (a.mul ((u.mul (a.mul a)).mul (constant 2)))
  exact ((b.pow b).mul b).mul a


private theorem against (ta : Builds e n (fun x => table (A x)))
    (tb : Builds e n (fun x => table (B x))) (C : ∀ x, Aut (l x))
    (c : Major e n (fun x => (C x).states)) (want : Bool)
    (spec : ∀ x t, (C x).accepts t ↔ ((B x).accepts t ↔ want = true)) :
    Judges e n (fun x => ∀ t, (A x).accepts t → ¬(C x).accepts t) := by
  obtain ⟨k,build,le⟩ := Major.ternary bound bound_builds
    (major (alphabet ta)) (major (countStates ta)) c
  let check (x : X) (g : Graph (l x) (k x)) :=
    !(accepts (A x) g && decide ((accepts (B x) g).toNat = want.toNat))
  have ok : Tests e n (fun x => (graphs (l x) (k x)).elems.all (check x)) := by
    apply everyTest _ (fun _ => Graph.code) _ (graph_codes (alphabet ta) build)
    intro Y d m p h g i
    exact Tests.neg (Tests.both (member _ g (h ta) i (h build))
      (Builds.equal (member _ g (h tb) i (h build)) (constant want.toNat)))
  apply judge ok
  intro x
  have good (g : Graph (l x) (k x)) :
      check x g = true ↔ ((A x).accepts g.tree → ¬(C x).accepts g.tree) := by
    rw [spec,← accepts_iff,← accepts_iff]
    unfold check
    cases accepts (A x) g <;> cases accepts (B x) g <;> cases want <;> decide
  rw [List.all_eq_true]
  constructor
  · intro test t ha hc
    obtain ⟨g,i,j⟩ := small_le (A x).read (C x) (((A x).accepts_iff t).mpr ha) hc (le x)
    exact (good g).mp (test g (Listing.covers _ _)) (((A x).accepts_iff _).mp i) j
  · intro all g _
    exact (good g).mpr (all _)

theorem disjoint (ta : Builds e n (fun x => table (A x)))
    (tb : Builds e n (fun x => table (B x))) :
    Judges e n (fun x => ∀ t, (A x).accepts t → ¬(B x).accepts t) := by
  have r := against ta tb (fun x => (B x).read) (major (countStates tb)) true
    (by intro x t; simp [Table.accepts_iff])
  exact r.congr (by intro x; simp [Table.accepts_iff])

theorem inclusion (ta : Builds e n (fun x => table (A x)))
    (tb : Builds e n (fun x => table (B x))) :
    Judges e n (fun x => ∀ t, (A x).accepts t → (B x).accepts t) := by
  have c := major (comp_builds (alphabet tb) (countStates tb) tb)
  have r := against ta tb (fun x => guidableComplement.build (B x).read)
    (c.mono (fun x => comp_le (B x).read (color_bound _))) false
    (by intro x t; simp [guidableComplement.correct,Table.accepts_iff])
  exact r.congr (by intro x; simp [guidableComplement.correct,Table.accepts_iff])

end Pilot.Finite
