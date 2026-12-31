import Cost.PilotFOParse
import Cost.PilotSyntax

/-! Uniform conversion from the literal two-name codes to the scoped
prefix codes used by the general Pilot formula test. -/
namespace Cost.Computation
open Pilot Index Pilot.Games
open Cost.Machine.Shape.Five Cost.Syntax

variable {X : Type 1} {e : X → Store} {n : Nat}

private def unpackList (z : Nat) := (List.range (len z)).map (priority z)

private theorem unpack_pack (xs : List Nat) : unpackList (pack xs) = xs := by
  unfold unpackList
  apply List.ext_getElem (by simp [len_ok])
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,priority_eq _ _ hj]

private def cat (a b : Nat) := pack (unpackList a ++ unpackList b)

private theorem cat_pack (xs ys : List Nat) : cat (pack xs) (pack ys) = pack (xs ++ ys) := by
  simp [cat,unpack_pack]

private theorem unpackList_build {z : X → Nat} (hz : Builds e n z) :
    Listed e n (fun x => unpackList (z x)) :=
  tabulate _ hz.len _ (fun _ p _ j => (p hz).atIndex j)

private theorem cat_build {a b : X → Nat} (A : Builds e n a) (B : Builds e n b) :
    Builds e n (fun x => cat (a x) (b x)) :=
  append (unpackList_build A) (unpackList_build B)

private def foWord : FO → Nat → Nat → Nat → List Nat
  | .member a x,d,u,v => [atom .subset (d+6) (pair (if x then v else u) (d+5-a.number))]
  | .successor b x y,d,u,v =>
    [atom (.child b) (d+6) (pair (if x then v else u) (if y then v else u))]
  | .neg p,d,u,v => token .neg (d+6) :: foWord p d u v
  | .conj p q,d,u,v => token .conj (d+6) :: (foWord p d u v ++ foWord q d u v)
  | .ex x p,d,u,v => token .ex (d+6) :: token .conj (d+7) :: atom .singleton (d+7) 0 ::
    foWord p (d+1) (if x then u+1 else 0) (if x then 0 else v+1)

private theorem shift_val {k : Nat} (x : Var Empty k) :
    (variableIndex (Embed.shift x)).val = (variableIndex x).val+1 := by
  cases x with
  | inl a => exact nomatch a
  | inr i => rfl

private theorem names_val (a : Name) : (variableIndex (Embed.names a)).val = 4-a.number := by
  cases a <;> rfl

private theorem foWord_correct (f : FO) {d : Nat} (s : Name → Var Empty (d+6))
    (q : Bool → Var Empty (d+6))
    (hs : ∀ a, (variableIndex (s a)).val = d+5-a.number) :
    ordinary (Embed.translate f s q) =
      foWord f d (variableIndex (q false)).val (variableIndex (q true)).val := by
  induction f generalizing d with
  | member a x => cases x <;> simp [foWord,ordinary,Embed.translate,hs]
  | successor b x y => cases x <;> cases y <;> simp [foWord,ordinary,Embed.translate]
  | neg a ih => simp only [Embed.translate,ordinary,foWord,ih _ _ hs]
  | conj a b i j => simp only [Embed.translate,ordinary,foWord,i _ _ hs,j _ _ hs]
  | ex x a ih =>
    simp only [Embed.translate,ordinary,foWord,List.singleton_append]
    rw [ih (d := d+1) _ _ (by
      intro a
      rw [shift_val,hs]
      have r : a.number ≤ 4 := by cases a <;> decide
      omega)]
    cases x <;> simp [shift_val,Embed.zero] <;> simp [variableIndex]

private def tab (w : Nat) (f : Nat → Nat) := pack ((List.range w).map f)

private theorem tab_get {w k : Nat} (f : Nat → Nat) (h : k < w) :
    priority (tab w f) k = f k := by
  unfold tab
  rw [priority_eq _ _ (by simpa using h),List.getElem_map,List.getElem_range]

private theorem tab4_build {w : X → Nat} (hw : Builds e n w) (f : X → Nat → Nat → Nat → Nat → Nat)
    (stepF : ∀ {Y : Type 1} {d : Y → Store} {m} (p : Y → X), Access e n d m p →
      ∀ a b c g : Y → Nat, Builds d m a → Builds d m b → Builds d m c → Builds d m g →
      Builds d m (fun y => f (p y) (a y) (b y) (c y) (g y))) :
    Builds e n (fun x => tab (w x) (fun z => tab (w x) (fun d => tab (w x) (fun u =>
      tab (w x) (f x z d u))))) := by
  apply tabulate _ hw
  intro Y D m p h z bz
  apply tabulate _ (h hw)
  intro Z E k q j d bd
  apply tabulate _ (j (h hw))
  intro V F l r t u bu
  apply tabulate _ (t (j (h hw)))
  intro W G s o v w bw
  exact stepF _ (h.comp (j.comp (t.comp v))) _ _ _ _
    (v (t (j bz))) (v (t bd)) (v bu) bw

private def lookup4 (t z d u v : Nat) :=
  priority (priority (priority (priority t z) d) u) v

private theorem lookup4_build {t z d u v : X → Nat} (ht : Builds e n t) (hz : Builds e n z)
    (hd : Builds e n d) (hu : Builds e n u) (hv : Builds e n v) :
    Builds e n (fun x => lookup4 (t x) (z x) (d x) (u x) (v x)) :=
  (((ht.atIndex hz).atIndex hd).atIndex hu).atIndex hv

private def renderBase (w : Nat) : Nat :=
  tab w (fun _z => tab w (fun d => tab w (fun u =>
    tab w (fun v => pack (foWord (.member .input false) d u v)))))

private theorem lookup_renderBase {w z d u v : Nat} (hz : z < w) (hd : d < w)
    (hu : u < w) (hv : v < w) :
    lookup4 (renderBase w) z d u v = pack (foWord (.member .input false) d u v) := by
  unfold lookup4 renderBase
  rw [tab_get _ hz,tab_get _ hd,tab_get _ hu,tab_get _ hv]

private def renderCell (t z d u v : Nat) :=
  let w := tail z
  let a := head w
  let b := tail w
  let arity := d+6
  if head z = 0 then pack [atom .subset arity
    (pair (if isOne b then v else u) (d+5-min a 4))]
  else if head z = 1 then pack [atom (.child (isOne a)) arity
    (pair (if isOne (head b) then v else u) (if isOne (tail b) then v else u))]
  else if head z = 2 then pair (token .neg arity + 1) (lookup4 t w d u v)
  else if head z = 3 then pair (token .conj arity + 1)
    (cat (lookup4 t a d u v) (lookup4 t b d u v))
  else pair (token .ex arity + 1) (pair (token .conj (arity+1) + 1)
    (pair (atom .singleton (arity+1) 0 + 1)
      (lookup4 t b (d+1) (if isOne a then u+1 else 0) (if isOne a then 0 else v+1))))

private theorem atom_build (op : Op) {k a : X → Nat} (hk : Builds e n k) (ha : Builds e n a) :
    Builds e n (fun x => atom op (k x) (a x)) :=
  (constant op.tag).pair (hk.pair ha)

private theorem token_build (op : Op) {k : X → Nat} (hk : Builds e n k) :
    Builds e n (fun x => token op (k x)) :=
  (constant op.tag).pair hk

private theorem renderCell_build {t z d u v : X → Nat} (ht : Builds e n t) (hz : Builds e n z)
    (hd : Builds e n d) (hu : Builds e n u) (hv : Builds e n v) :
    Builds e n (fun x => renderCell (t x) (z x) (d x) (u x) (v x)) := by
  unfold renderCell
  have w := hz.tail
  have a := w.head
  have b := w.tail
  have arity := hd.add (constant 6)
  have name : Builds e n (fun x => min (head (tail (z x))) 4) :=
    (a.sub (a.sub (constant 4))).congr (by intro x; omega)
  have vx := choose_build (isOne_build b.head) hv hu
  have vy := choose_build (isOne_build b.tail) hv hu
  apply choose_eq_build hz.head 0
  · exact (atom_build .subset arity ((choose_build (isOne_build b) hv hu).pair
      ((hd.add (constant 5)).sub name))).succ.pair (constant 0)
  apply choose_eq_build hz.head 1
  · exact choose_build (isOne_build a)
      ((atom_build (.child true) arity (vx.pair vy)).succ.pair (constant 0))
      ((atom_build (.child false) arity (vx.pair vy)).succ.pair (constant 0))
      |>.congr (by intro x; cases isOne (head (tail (z x))) <;> simp [pack])
  apply choose_eq_build hz.head 2
  · exact (token_build .neg arity).succ.pair (lookup4_build ht w hd hu hv)
  apply choose_eq_build hz.head 3
  · exact (token_build .conj arity).succ.pair
      (cat_build (lookup4_build ht a hd hu hv) (lookup4_build ht b hd hu hv))
  exact (token_build .ex arity).succ.pair ((token_build .conj arity.succ).succ.pair
    ((atom_build .singleton arity.succ (constant 0)).succ.pair
      (lookup4_build ht b hd.succ (choose_build (isOne_build a) hu.succ (constant 0))
        (choose_build (isOne_build a) (constant 0) hv.succ))))


private def renderStage (w : Nat) : Nat → Nat
  | 0 => renderBase w
  | k+1 => tab w (fun z => tab w (fun d => tab w (fun u =>
    tab w (fun v => renderCell (renderStage w k) z d u v))))

private theorem lookup_renderStage_succ {w k z d u v : Nat} (hz : z < w) (hd : d < w)
    (hu : u < w) (hv : v < w) :
    lookup4 (renderStage w (k+1)) z d u v = renderCell (renderStage w k) z d u v := by
  unfold lookup4
  rw [renderStage,tab_get _ hz,tab_get _ hd,tab_get _ hu,tab_get _ hv]

private theorem lookup_renderStage {w k z d u v : Nat} (hz : z < w)
    (hd : d+k < w) (hu : u+k < w) (hv : v+k < w) :
    lookup4 (renderStage w k) z d u v = pack (foWord (Parse.read k z) d u v) := by
  induction k generalizing z d u v with
  | zero => exact lookup_renderBase hz (by omega) (by omega) (by omega)
  | succ k ih =>
    rw [lookup_renderStage_succ hz (by omega) (by omega) (by omega)]
    unfold renderCell Parse.read
    dsimp only
    have h₁ : tail z < w := Nat.lt_of_le_of_lt (tail_le z) hz
    have h₂ : head (tail z) < w := Nat.lt_of_le_of_lt (head_le _) h₁
    have h₃ : tail (tail z) < w := Nat.lt_of_le_of_lt (tail_le _) h₁
    rw [ih h₁ (by omega) (by omega) (by omega),
      ih h₂ (by omega) (by omega) (by omega),
      ih h₃ (by omega) (by omega) (by omega)]
    obtain _|_|_|_|j := head z
    · simp [foWord,nameCode,show Parse.bit = isOne from rfl]
    · simp [foWord,show Parse.bit = isOne from rfl]
    · simp [foWord,pack]
    · simp [foWord,pack,cat_pack]
    · cases e : isOne (head (tail z)) <;>
        simp [e,foWord,pack,show Parse.bit = isOne from rfl]
      · rw [ih h₃ (by omega) (by omega) (by omega)]
      · rw [ih h₃ (by omega) (by omega) (by omega)]

private theorem renderStage_build {z : X → Nat} (hz : Builds e n z) :
    Builds e n (fun x => renderStage (z x+1) (z x)) := by
  apply bounded (fun x k => renderStage (z x+1) k) hz
  · refine tab4_build hz.succ (fun _ _ d u v => pack (foWord (.member .input false) d u v)) ?_
    intro Y D m p h z d u v bz bd bu bv
    exact (atom_build .subset (bd.add (constant 6)) (bu.pair (bd.add (constant 5)))).succ.pair
      (constant 0)
  · intro k hk
    have lim := (iter_access (g := z) hk (fun x j => renderStage (z x+1) j) hz).succ
    have acc := iter_acc (e := e) (n := n) (g := z) k (fun x j => renderStage (z x+1) j)
    exact tab4_build lim (fun x j d u v => renderCell (renderStage (z x.1+1) x.2.1.val) j d u v)
      (fun p h z d u v bz bd bu bv => renderCell_build (h acc) bz bd bu bv)

private theorem literal_build {z : X → Nat} (hz : Builds e n z) :
    Listed e n (fun x => foWord (Parse.parse (z x)) 0 0 0) :=
  (lookup4_build (renderStage_build hz) hz (constant 0) (constant 0) (constant 0)).congr
    (by
      intro x
      exact lookup_renderStage (Nat.lt_succ_self _) (by omega) (by omega) (by omega))

theorem ordinary_parse_build {z : X → Nat} (hz : Builds e n z) :
    Listed e n (fun x => ordinary (Embed.ordinary (Parse.parse (z x)))) := by
  apply (append (constant (pack [token .ex 5, token .conj 6, atom .root 6 0,
    token .conj 6, atom .singleton 6 0])) (literal_build hz)).congr
  intro x
  have E := foWord_correct (Parse.parse (z x)) (d := 0)
    (fun a => Embed.shift (Embed.names a)) (fun _ => Embed.zero 5) (by
      intro a
      rw [shift_val,names_val]
      have r : a.number ≤ 4 := by cases a <;> decide
      omega)
  simp only [Embed.ordinary,ordinary,List.singleton_append,E]
  rfl

theorem hard_parse_build {z : X → Nat} (hz : Builds e n z) :
    Builds e n (fun x => code (Embed.hard (Parse.parse (z x)))) := by
  apply (append (append (constant (pack [token .all 0, token .ex 1, token .all 2,
    token .ex 3, token .ex 4, token .conj 5, token .plain 5])) (ordinary_parse_build hz))
    (constant (pack [atom .size 5 0]))).congr
  intro x
  rfl

end Cost.Computation

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Cost.Computation.parse_valid, ``Cost.Computation.ordinary_parse_build,
      ``Cost.Computation.hard_parse_build] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
