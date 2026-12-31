import Pilot

/-! Dependent lists over finite data. Input elements may live in a
type depending on the instance, including types of finite functions. -/
namespace Pilot
universe u

variable {X : Type u} {e : X → Store} {n : Nat} {f g : X → Nat}

def len (z : Nat) := z - total (fun i => if head (drop z i) = 0 then 1 else 0) z

theorem len_ok (xs : List Nat) : len (pack xs) = xs.length := by
  have count (ys : List Nat) (m) (l : ys.length ≤ m) :
      total (fun i => if head (drop (pack ys) i) = 0 then 1 else 0) m = m - ys.length := by
    induction ys generalizing m with
    | nil =>
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [total,ih (by simp)]
        simp [pack,drop_zero,head,select,total]
    | cons a ys ih =>
      have shift (f : Nat → Nat) (n) : total f (n+1) = total (fun i => f (i+1)) n + f 0 := by
        induction n with
        | zero => simp [total]
        | succ n ih => rw [total,ih,total,Nat.add_right_comm]
      cases m with
      | zero => simp at l
      | succ m =>
        rw [shift]
        simp only [drop_succ]
        simp only [drop,pack,tail,head,select_pair,Nat.succ_ne_zero,ite_false,Nat.add_zero]
        rw [List.length_cons, Nat.succ_sub_succ_eq_sub]
        exact ih m (by simpa using l)
  unfold len
  rw [count xs _ (len_le _)]
  have := len_le xs
  omega

theorem Builds.len (a : Builds e n f) : Builds e n (fun x => len (f x)) := by
  unfold Pilot.len
  apply a.sub
  apply summation _ a
  intro k hk
  exact ((a.lift hk).drop (idx e n k)).head.ite (constant 0) (constant 1)

def Access (e : X → Store) (n : Nat) {Y : Type u} (d : Y → Store) (m : Nat) (p : Y → X) :=
  ∀ {f : X → Nat}, Builds e n f → Builds d m (fun y => f (p y))

theorem iter_access {k} (hk : k ≥ n) (v : X → Nat → Nat) :
    Access e n (inputAt e n k g v) (k+3) Sigma.fst := by
  intro f a
  exact (a.lift hk).pull (d := inputAt e n k g v) (fun y : Iter g => (y.1,v y.1 y.2.1.val,y.2.1.val,y.2.2))
    (Nat.le_refl _) (by intros; intro i _; rfl)

theorem iter_acc (k) (v : X → Nat → Nat) :
    Builds (inputAt e n k g v) (k+3) (fun y => v y.1 y.2.1.val) :=
  (proj (i := k) (by omega)).congr (by intro; simp [inputAt,extend,put])

theorem iter_index (k) (v : X → Nat → Nat) :
    Builds (inputAt e n k g v) (k+3) (fun y => y.2.1.val) :=
  (proj (i := k+2) (by omega)).congr (by intro; simp [inputAt,extend])


abbrev Listed (e : X → Store) (n : Nat) (xs : X → List Nat) :=
  Builds e n (fun x => pack (xs x))

theorem folds {A B : X → Type} (xs : ∀ x, List (A x)) (enc : ∀ x, A x → Nat)
    (out : ∀ x, B x → Nat) (F : ∀ x, A x → B x → B x) (ini : ∀ x, B x)
    (a : Listed e n (fun x => (xs x).map (enc x))) (base : Builds e n (fun x => out x (ini x)))
    (stepF : ∀ {Y : Type u} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : ∀ y, A (p y)) (v : ∀ y, B (p y)), Builds d m (fun y => enc (p y) (z y)) →
      Builds d m (fun y => out (p y) (v y)) → Builds d m (fun y => out (p y) (F (p y) (z y) (v y)))) :
    Builds e n (fun x => out x ((xs x).foldr (F x) (ini x))) := by
  let size := fun x => (xs x).length
  let r := fun x j => ((xs x).drop (size x - j)).foldr (F x) (ini x)
  let w := fun x j => out x (r x j)
  have length : Builds e n size := a.len.congr (by intro; rw [len_ok,List.length_map])
  suffices Builds e n (fun x => w x (size x)) from
    this.congr (by intro; simp [w,r])
  apply bounded w length (base.congr (by intro; simp [w,r,size]))
  intro k hk
  let d := inputAt e n k size w
  have access : Access e n d (k+3) Sigma.fst := iter_access hk w
  let i (y : Iter size) := size y.1 - (y.2.1.val+1)
  have lt (y : Iter size) : i y < (xs y.1).length := by
    have := y.2.1.isLt
    change i y < size y.1
    unfold i
    omega
  have elem : Builds d (k+3) (fun y => enc y.1 ((xs y.1)[i y]'(lt y))) := by
    apply ((access a).drop ((access length).sub (iter_index k w).succ)).head.pred.congr
    intro y
    change priority _ (i y) = _
    rw [priority_eq _ _ (by simpa using lt y),List.getElem_map]
  apply (stepF _ access _ (fun y => r y.1 y.2.1.val) elem (iter_acc k w)).congr
  intro y
  simp only [w,r]
  rw [List.drop_eq_getElem_cons (lt y),List.foldr_cons]
  have h : i y + 1 = size y.1 - y.2.1.val := by
    have := y.2.1.isLt
    unfold i
    omega
  rw [h]


theorem maps {A : X → Type} (xs : ∀ x, List (A x)) (enc F : ∀ x, A x → Nat)
    (a : Listed e n (fun x => (xs x).map (enc x)))
    (stepF : ∀ {Y : Type u} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : ∀ y, A (p y)), Builds d m (fun y => enc (p y) (z y)) →
      Builds d m (fun y => F (p y) (z y))) :
    Listed e n (fun x => (xs x).map (F x)) := by
  apply (folds (e := e) (n := n) xs enc (fun _ => pack)
    (fun x z l => F x z :: l) (fun _ => []) a (constant 0)
    (fun p h z _ b c => (stepF p h z b).succ.pair c)).congr
  intro x
  congr 1
  dsimp only
  induction xs x <;> simp_all only [List.foldr_cons,List.map_cons,List.foldr_nil,List.map_nil]

theorem append {xs ys : X → List Nat} (a : Listed e n xs) (b : Listed e n ys) :
    Listed e n (fun x => xs x ++ ys x) := by
  apply (folds xs (fun _ => id) (fun _ => pack) (fun _ => List.cons) ys
    (by simpa using a) b (fun _ _ _ _ x y => x.succ.pair y)).congr
  intro x
  simp

theorem flats {xs : X → List Nat} (F : X → Nat → List Nat) (a : Listed e n xs)
    (stepF : ∀ {Y : Type u} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : Y → Nat), Builds d m z → Listed d m (fun y => F (p y) (z y))) :
    Listed e n (fun x => (xs x).flatMap (F x)) := by
  apply (folds xs (fun _ => id) (fun _ => pack) (fun x z l => F x z ++ l)
    (fun _ => []) (by simpa using a) (constant 0)
    (fun p h z _ b c => append (stepF p h z b) c)).congr
  intro x
  congr 1
  dsimp only
  induction xs x <;> simp_all only [List.foldr_cons,List.flatMap_cons,List.foldr_nil,List.flatMap_nil]

open Index

def array {A : Type} (code : A → Nat) {m : Nat} (v : Fin m → A) :=
  pack (List.ofFn (fun i => code (v i)))

theorem array_read {A : Type} (code : A → Nat) {m : Nat} (v : Fin m → A) (i : Fin m) :
    priority (array code v) i.val = code (v i) := by
  unfold array
  rw [priority_eq _ _ (by simp),List.getElem_ofFn]

theorem arrays {A : X → Type} (xs : ∀ x, List (A x)) (enc : ∀ x, A x → Nat)
    (a : Listed e n (fun x => (xs x).map (enc x))) (count : Builds e n g) :
    Listed e n (fun x => (Enumeration.functions (xs x) (g x)).map (array (enc x))) := by
  let l := fun x j => (Enumeration.functions (xs x) j).map (array (enc x))
  apply bounded (fun x j => pack (l x j)) count
  · exact (constant (pack [0])).congr (by intro; simp [l,Enumeration.functions,array,pack])
  intro k hk
  let d := inputAt e n k g (fun x j => pack (l x j))
  have access : Access e n d (k+3) Sigma.fst := iter_access hk _
  apply (flats (xs := fun y : Iter g => l y.1 y.2.1.val)
    (fun y u => (xs y.1).map (fun v => pair (enc y.1 v + 1) u)) (iter_acc k _) (by
      intro Y d' m p h z b
      exact maps (fun y => xs (p y).1) (fun y => enc (p y).1) _ (h (access a))
        (fun j hj _ c => c.succ.pair (hj b)))).congr
  intro y
  simp only [l,Enumeration.functions,List.flatMap_map,List.map_flatMap,List.map_map]
  congr 2
  funext t
  apply List.map_congr_left
  intro v _
  simp [array,List.ofFn_succ,pack]


abbrev Tests (e : X → Store) (n : Nat) (p : X → Bool) :=
  Builds e n (fun x => (p x).toNat)

variable {a b : X → Bool}

theorem Tests.neg (h : Tests e n a) : Tests e n (fun x => !(a x)) :=
  ((constant 1).sub h).congr (by intro x; dsimp only; cases a x <;> rfl)

theorem Tests.both (h : Tests e n a) (l : Tests e n b) :
    Tests e n (fun x => a x && b x) :=
  (Builds.mul h l).congr (by intro x; dsimp only; cases a x <;> cases b x <;> rfl)

theorem Tests.either (h : Tests e n a) (l : Tests e n b) :
    Tests e n (fun x => a x || b x) :=
  (Builds.max h l).congr (by intro x; dsimp only; cases a x <;> cases b x <;> rfl)

theorem Builds.equal (h : Builds e n f) (l : Builds e n g) :
    Tests e n (fun x => decide (f x = g x)) :=
  (h.ite l (constant 1)).congr (by intro x; by_cases eq : f x = g x <;> simp [eq])

theorem Builds.le (h : Builds e n f) (l : Builds e n g) :
    Tests e n (fun x => decide (f x ≤ g x)) :=
  ((h.sub l).equal (constant 0)).congr (by intro x; simp [Nat.sub_eq_zero_iff_le])

theorem Builds.atIndex (h : Builds e n f) (l : Builds e n g) :
    Builds e n (fun x => priority (f x) (g x)) := (h.drop l).head.pred

theorem Checks {A : X → Type} (xs : ∀ x, List (A x)) (enc : ∀ x, A x → Nat)
    (F : ∀ x, A x → Bool) (all : Bool)
    (a : Listed e n (fun x => (xs x).map (enc x)))
    (stepF : ∀ {Y : Type u} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : ∀ y, A (p y)), Builds d m (fun y => enc (p y) (z y)) →
      Tests d m (fun y => F (p y) (z y))) :
    Tests e n (fun x => if all then (xs x).all (F x) else (xs x).any (F x)) := by
  let op := fun (x : X) (z : A x) b => if all then F x z && b else F x z || b
  apply (folds xs enc (fun _ => Bool.toNat) op (fun _ => all) a (constant _) (by
    intro Y d m p hp z v b c
    have q := stepF p hp z b
    cases all
    · exact q.either (b := v) c
    · exact q.both (b := v) c)).congr
  intro x
  dsimp only
  congr 1
  cases all <;> induction xs x <;> simp_all [op]

theorem someTests {A : X → Type} (xs : ∀ x, List (A x)) (enc : ∀ x, A x → Nat)
    (F : ∀ x, A x → Bool)
    (a : Listed e n (fun x => (xs x).map (enc x)))
    (stepF : ∀ {Y : Type u} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : ∀ y, A (p y)), Builds d m (fun y => enc (p y) (z y)) →
      Tests d m (fun y => F (p y) (z y))) :
    Tests e n (fun x => (xs x).any (F x)) := Checks xs enc F false a stepF

theorem everyTest {A : X → Type} (xs : ∀ x, List (A x)) (enc : ∀ x, A x → Nat)
    (F : ∀ x, A x → Bool)
    (a : Listed e n (fun x => (xs x).map (enc x)))
    (stepF : ∀ {Y : Type u} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ (z : ∀ y, A (p y)), Builds d m (fun y => enc (p y) (z y)) →
      Tests d m (fun y => F (p y) (z y))) :
    Tests e n (fun x => (xs x).all (F x)) := Checks xs enc F true a stepF

theorem Access.comp {Y Z : Type u} {d : Y → Store} {m} {p : Y → X}
    {c : Z → Store} {j} {r : Z → Y} (h : Access e n d m p) (b : Access d m c j r) :
    Access e n c j (fun z => p (r z)) := fun a => b (h a)
end Pilot
