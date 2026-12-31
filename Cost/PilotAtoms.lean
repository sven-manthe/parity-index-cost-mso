import Cost.PilotLang
import Cost.PilotVariable

/-! Uniform tables for predicates on individual labels and edges. -/
namespace Cost.Computation
open Index Index.Factor Pilot Pilot.Games Pilot.Tree.Joint
variable {X : Type 1} {e : X → Store} {n : Nat} {k : X → Nat}

theorem bitTest (h : Builds e n k) {i : ∀ x, Fin (k x)}
    (b : Builds e n (fun x => (i x).val)) {a : ∀ x, Fin (count (k x))}
    (j : Builds e n (fun x => (a x).val)) :
    Tests e n (fun x => (letters (k x)).read (a x) (i x)) :=
  ((vectorRead (present h) j).atIndex b).congr (by intro x; exact array_read ..)

private theorem localTest (h : Builds e n k) (init : ∀ x, Bits (k x) → Bool)
    (rule : ∀ x, Bits (k x) → Bits (k x) → Bits (k x) → Bool)
    (ci : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ a : ∀ y, Fin (count (k (p y))), Builds d m (fun y => (a y).val) →
      Tests d m (fun y => init (p y) ((letters _).read (a y))))
    (cr : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ a b c : ∀ y, Fin (count (k (p y))),
      Builds d m (fun y => (a y).val) → Builds d m (fun y => (b y).val) →
      Builds d m (fun y => (c y).val) →
      Tests d m (fun y => rule (p y) ((letters _).read (a y))
        ((letters _).read (b y)) ((letters _).read (c y)))) :
    Lang e n (fun x t => init x (t []) = true ∧
      ∀ u, rule x (t u) (t (u++[false])) (t (u++[true])) = true) := by
  let R x := Reg.test (init x) (rule x) (fun _ => 0)
  let A x := (R x).code (letters (k x)).read
  refine ⟨fun x => Table.write (A x),?_,?_⟩
  · have s := Games.size (present h).lst
    apply writeVar A s s
    · exact ci
    · intro Y d m p hp q w
      exact constant 0
    · intro Y d m p hp a q u v wa wq wu wv
      apply ((wa.equal wq).both (cr p hp q u v wq wu wv)).congr
      intro y
      simp only [A,R,Reg.test,Reg.basic]
      have eq : (a y).val = (q y).val ↔ a y = q y := ⟨Fin.ext, congrArg Fin.val⟩
      exact congrArg (fun c : Bool => (c && rule (p y) ((letters _).read (q y))
        ((letters _).read (u y)) ((letters _).read (v y))).toNat) (Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using eq))
  · intro x t
    rw [← Table.accepts_iff,Table.read_write]
    simpa [Reg.zero,read] using (R x).iff ((letters (k x)).read) t

theorem Lang.bot (h : Builds e n k) : Lang e n (k := k) (fun _ _ => False) :=
  (localTest h (fun _ _ => false) (fun _ _ _ _ => true)
    (fun _ _ _ _ => constant 0) (fun _ _ _ _ _ _ _ _ => constant 1)).congr (by simp)

theorem Lang.root (h : Builds e n k) {i : ∀ x, Fin (k x)}
    (a : Builds e n (fun x => (i x).val)) :
    Lang e n (fun x t => t [] (i x) = true) :=
  (localTest h (fun x l => l (i x)) (fun _ _ _ _ => true)
    (fun _ hp _ v => bitTest (hp h) (hp a) v)
    (fun _ _ _ _ _ _ _ _ => constant 1)).congr (by simp)

theorem Lang.subset (h : Builds e n k) {i j : ∀ x, Fin (k x)}
    (a : Builds e n (fun x => (i x).val)) (b : Builds e n (fun x => (j x).val)) :
    Lang e n (fun x t => ∀ u, t u (i x) = true → t u (j x) = true) := by
  refine (localTest h (fun _ _ => true) (fun x l _ _ => !l (i x) || l (j x))
    (fun _ _ _ _ => constant 1)
    (fun _ hp _ _ _ v _ _ => (bitTest (hp h) (hp a) v).neg.either
      (bitTest (hp h) (hp b) v))).congr ?_
  intro x t
  simp [Bool.or_eq_true, Classical.or_iff_not_imp_left]

theorem Lang.child (h : Builds e n k) {i j : ∀ x, Fin (k x)}
    (a : Builds e n (fun x => (i x).val)) (dir : Bool)
    (b : Builds e n (fun x => (j x).val)) :
    Lang e n (fun x t => ∀ u, t u (i x) = true → t (u++[dir]) (j x) = true) := by
  refine (localTest h (fun _ _ => true)
    (fun x l s t => !l (i x) || (if dir then t else s) (j x))
    (fun _ _ _ _ => constant 1) (by
      intro Y d m p hp u v w a' b' c'
      cases dir
      · exact (bitTest (hp h) (hp a) a').neg.either (bitTest (hp h) (hp b) b')
      · exact (bitTest (hp h) (hp a) a').neg.either (bitTest (hp h) (hp b) c'))).congr ?_
  intro x t
  cases dir <;> simp [Bool.or_eq_true, Classical.or_iff_not_imp_left]

theorem Lang.empty (h : Builds e n k) {i : ∀ x, Fin (k x)}
    (a : Builds e n (fun x => (i x).val)) :
    Lang e n (fun x t => ∀ u, t u (i x) = false) :=
  (localTest h (fun _ _ => true) (fun x l _ _ => !l (i x))
    (fun _ _ _ _ => constant 1)
    (fun _ hp _ _ _ v _ _ => (bitTest (hp h) (hp a) v).neg)).congr (by simp)

end Cost.Computation
