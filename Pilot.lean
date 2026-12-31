import Lean.Elab.Command
import Index.Tables
import Index.Direct
import Lean.Util.CollectAxioms

/-! A machine pilot for the numerical part of direct synthesis.
The instruction table is finite. Each instruction sees one tape
head and can change that cell and move the head by at most one.
Each unary tape has a blank on the left of the current number. -/
namespace Pilot
universe u v
abbrev Store := Nat → Nat

def put {α : Type} (s : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j = i then v else s j

@[simp] theorem here {α : Type} (s : Nat → α) (i : Nat) (v : α) :
    put s i v i = v := by simp [put]

theorem away {α : Type} {s : Nat → α} {i j : Nat} {v : α} (h : j ≠ i) :
    put s i v j = s j := by simp [put,h]

inductive Cmd
  | inc (i : Nat)
  | dec (i : Nat)
  | seq (a b : Cmd)
  | loop (i : Nat) (body : Cmd)
open Cmd

infixr:60 " ;; " => Cmd.seq

inductive Run : Cmd → Store → Store → Prop
  | inc : Run (.inc i) s (put s i (s i + 1))
  | dec : Run (.dec i) s (put s i (s i - 1))
  | seq : Run a s t → Run b t u → Run (a ;; b) s u
  | stop : s i = 0 → Run (.loop i c) s s
  | again : s i ≠ 0 → Run c s t → Run (.loop i c) t u → Run (.loop i c) s u

/-- Each tape is indexed relative to its head. -/
abbrev Tape := Int → Bool
def unary (n : Nat) : Tape := fun j => decide (0 ≤ j ∧ j < n)

inductive Op
  | left (i : Nat)
  | mark (i : Nat)
  | pop (i : Nat)
  | onBlank (i target : Nat)
  | goto (target : Nat)

abbrev Bank (n : Nat) := Fin n → Tape
def encode (n : Nat) (s : Store) : Bank n := fun i => unary (s i.val)

def change {n : Nat} (t : Bank n) (i : Nat) (f : Tape → Tape) : Bank n :=
  fun j => if j.val = i then f (t j) else t j

def Op.act {n : Nat} (pc : Nat) (t : Bank n) : Op → Nat × Bank n
  | .left i => (pc+1,change t i fun a j => a (j-1))
  | .mark i => (pc+1,change t i fun a j => if j = 0 then true else a j)
  | .pop i => (pc+1,change t i fun a j =>
      if a 0 then (if j = -1 then false else a (j+1)) else a j)
  | .onBlank i dest =>
    (if h : i < n then (if t ⟨i,h⟩ 0 then pc+1 else dest) else dest,t)
  | .goto dest => (dest,t)

/-- Execution stops at the first missing instruction. -/
def step {n : Nat} (p : List Op) (z : Nat × Bank n) : Option (Nat × Bank n) :=
  p[z.1]?.map (Op.act z.1 z.2)

inductive Reaches {n : Nat} (p : List Op) : Nat × Bank n → Nat × Bank n → Prop
  | refl : Reaches p a a
  | cons : step p a = some b → Reaches p b c → Reaches p a c

theorem Reaches.trans {n} {p : List Op} {a b c : Nat × Bank n}
    (h : Reaches p a b) (g : Reaches p b c) : Reaches p a c := by
  induction h with
  | refl => exact g
  | cons e _ ih => exact .cons e (ih g)

def width : Cmd → Nat
  | .inc i | .dec i => i + 1
  | .seq a b => max (width a) (width b)
  | .loop i c => max (i+1) (width c)

def size : Cmd → Nat
  | .inc _ => 2
  | .dec _ => 1
  | .seq a b => size a + size b
  | .loop _ c => 1 + size c + 1

def code (k : Nat) : Cmd → List Op
  | .inc i => [.left i,.mark i]
  | .dec i => [.pop i]
  | .seq a b => code k a ++ code (k + size a) b
  | .loop i c => .onBlank i (k + size (.loop i c)) :: (code (k+1) c ++ [.goto k])

@[simp] theorem code_len (k : Nat) (c : Cmd) : (code k c).length = size c := by
  induction c generalizing k <;> simp [size,code, *] <;> omega

theorem one {n : Nat} (a : List Op) (o : Op) (b : List Op) (t : Bank n) :
    Reaches (a ++ o :: b) (a.length,t) (o.act a.length t) := by
  apply Reaches.cons _ Reaches.refl
  simp [step]

theorem add_unary (n i : Nat) (s : Store) :
    change (change (encode n s) i (fun a j => a (j-1))) i
      (fun a j => if j = 0 then true else a j) =
    encode n (put s i (s i + 1)) := by
  funext k j
  by_cases e : k.val = i
  · simp [change,e,encode,put,unary]
    apply Bool.eq_iff_iff.mpr; simp; omega
  · simp [change,encode,put,e]

theorem rem_unary (n i : Nat) (s : Store) :
    change (encode n s) i (fun a j =>
      if a 0 then (if j = -1 then false else a (j+1)) else a j) =
    encode n (put s i (s i - 1)) := by
  funext k j
  by_cases e : k.val = i
  · simp [change,e,encode,put,unary]
    split <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  · simp [change,encode,put,e]

theorem compiled {c s t} (h : Run c s t) (n : Nat) (hw : width c ≤ n)
    (a b : List Op) :
    Reaches (a ++ code a.length c ++ b) (a.length,encode n s)
      (a.length + size c,encode n t) := by
  induction h generalizing a b with
  | @inc i s =>
    have u := one a (.left i) (.mark i :: b) (encode n s)
    have v := one (a ++ [.left i]) (.mark i) b (change (encode n s) i (fun x j => x (j-1)))
    simp only [Op.act,List.append_assoc,List.cons_append,List.nil_append,List.length_append,
      List.length_cons,List.length_nil, add_unary] at u v
    simpa [code,size] using u.trans v
  | @dec i s =>
    simpa only [code,size,Op.act,rem_unary,List.append_assoc,List.cons_append,List.nil_append] using one a (.pop i) b (encode n s)
  | @seq x s t y z f g ih jh =>
    simp only [width, Nat.max_le] at hw
    have u := ih hw.1 a (code (a.length + size x) y ++ b)
    have v := jh hw.2 (a ++ code a.length x) b
    simp only [List.append_assoc,List.length_append,code_len] at u v
    simpa only [code,size,List.append_assoc,Nat.add_assoc] using u.trans v
  | @stop s i c hz =>
    simp only [width,Nat.max_le] at hw
    have u := one a (.onBlank i (a.length + size (.loop i c)))
      (code (a.length+1) c ++ [.goto a.length] ++ b) (encode n s)
    simpa [code,Op.act,show i < n from hw.1,encode,unary,hz] using u
  | @again s c t i z hn f g ih jh =>
    have w := hw
    simp only [width,Nat.max_le] at hw
    let o := Op.onBlank i (a.length + size (.loop i c))
    let l := code (a.length+1) c
    have u := one a o (l ++ [.goto a.length] ++ b) (encode n s)
    have v := ih hw.2 (a ++ [o]) (.goto a.length :: b)
    have j := one (a ++ [o] ++ l) (.goto a.length) b (encode n t)
    have r := jh w a b
    have isSet : encode n s ⟨i,hw.1⟩ 0 = true := by simp [encode,unary,Nat.pos_of_ne_zero hn]
    simp only [o,l,Op.act,show i < n from hw.1,dite_true,isSet,ite_true,
      List.append_assoc,List.length_append,code_len,List.length_cons,List.length_nil,
      List.cons_append,List.nil_append,code] at u v j r ⊢
    rw [Nat.add_comm (size c) 1,← Nat.add_assoc] at j
    exact u.trans (v.trans (j.trans r))


section
variable {s t u : Store} {n m i j : Nat}

def Keep (n : Nat) (s t : Store) := ∀ j < n, t j = s j

theorem Keep.weaken (h : Keep n s t) (le : m ≤ n) : Keep m s t :=
  fun _ l => h _ (Nat.lt_of_lt_of_le l le)
theorem Keep.trans (a : Keep n s t) (b : Keep n t u) : Keep n s u :=
  fun _ l => (b _ l).trans (a _ l)

def clear (i : Nat) := loop i (dec i)
def move (i j : Nat) := loop i (dec i ;; inc j)

@[simp] theorem put_same (s : Store) (i : Nat) : put s i (s i) = s := by
  funext j; by_cases e : j = i <;> simp [put,e]

@[simp] theorem put_twice (s : Store) (i a b : Nat) :
    put (put s i a) i b = put s i b := by
  funext j; by_cases e : j = i <;> simp [put,e]

theorem clear_run (i : Nat) (s : Store) : Run (clear i) s (put s i 0) := by
  generalize e : s i = n
  induction n generalizing s with
  | zero => rw [← e,put_same]; exact .stop e
  | succ n ih =>
    apply Run.again (by omega) Run.dec
    simpa [clear] using ih (put s i (s i - 1)) (by simp [e])

theorem move_run (h : i ≠ j) (s : Store) :
    Run (move i j) s (put (put s i 0) j (s j + s i)) := by
  generalize e : s i = n
  induction n generalizing s with
  | zero =>
    rw [Nat.add_zero,← e,put_same,put_same]; exact .stop e
  | succ n ih =>
    apply Run.again (by omega) (.seq .dec .inc)
    rw [away (Ne.symm h)]
    have r := ih (put (put s i (s i-1)) j (s j + 1)) (by rw [away h,here,e]; rfl)
    rw [here,Nat.add_right_comm] at r
    rw [move, Nat.add_assoc] at r; refine Eq.mp (congrArg (Run _ _) ?_) r
    funext l
    by_cases f : l = i <;> by_cases g : l = j <;> simp [put,f,g]

def copy (i k : Nat) :=
  clear k ;; clear (k+1) ;; loop i (dec i ;; inc k ;; inc (k+1)) ;; move (k+1) i

theorem duplicate (s : Store) (h : i < n) :
    ∃ t, Run (loop i (dec i ;; inc n ;; inc (n+1))) s t ∧
      t i = 0 ∧ t n = s n + s i ∧ t (n+1) = s (n+1) + s i ∧
      ∀ j < n, j ≠ i → t j = s j := by
  generalize e : s i = m
  induction m generalizing s with
  | zero => exact ⟨s,.stop e,e,rfl,rfl,fun _ _ _ => rfl⟩
  | succ m ih =>
    let t := put (put (put s i (s i - 1)) n (s n + 1)) (n+1) (s (n+1) + 1)
    have it : Run (dec i ;; inc n ;; inc (n+1)) s t := by
      have g : Run (dec i ;; inc n ;; inc (n+1)) s _ := .seq .dec (.seq .inc .inc)
      rw [away (show n ≠ i by omega),away (show n+1 ≠ n by omega),
        away (show n+1 ≠ i by omega)] at g
      exact g
    obtain ⟨z,r,zero,p,q,w⟩ := ih t (by simp [t,put,show i ≠ n+1 by omega, (Nat.ne_of_lt h),e])
    refine ⟨z,.again (by omega) it r,zero,?_,?_,?_⟩
    · rw [p]; simp [t,put]; omega
    · rw [q]; simp [t]; omega
    · intro l a b
      rw [w l a b]
      simp [t,put,b,(Nat.ne_of_lt a),show l ≠ n+1 by omega]

theorem copy_run (s : Store) (h : i < n) :
    ∃ t, Run (copy i n) s t ∧ Keep n s t ∧ t n = s i := by
  let a := put (put s n 0) (n+1) 0
  obtain ⟨t,r,zero,p,q,w⟩ := duplicate a h
  refine ⟨_,.seq (clear_run ..) (.seq (clear_run ..) (.seq r
    (move_run (show n+1 ≠ i by omega) t))),?_,?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [here,zero,q]
      simp [a,put,(Nat.ne_of_lt h),show i ≠ n+1 by omega]
    · rw [away e,away (show j ≠ n+1 by omega),w _ hj e]
      simp [a,put,(Nat.ne_of_lt hj),show j ≠ n+1 by omega]
  · rw [away (Nat.ne_of_lt h).symm,away (show n ≠ n+1 by omega),p]
    simp [a,put,(Nat.ne_of_lt h),show i ≠ n+1 by omega]
end

section
variable {X : Type u} {Y : Type v} {e : X → Store} {n i : Nat} {f g : X → Nat}

/-- A program works with arbitrary scratch contents. It may read
the first n registers and must preserve every register below output k. -/
def Builds (e : X → Store) (n : Nat) (f : X → Nat) :=
  ∀ k ≥ n, ∃ c, ∀ x s, Keep n (e x) s →
    ∃ t, Run c s t ∧ Keep k s t ∧ t k = f x

theorem Builds.congr (b : Builds e n f) (eq : ∀ x, f x = g x) :
    Builds e n g := funext eq ▸ b

theorem Builds.pull {m : Nat} {d : Y → Store} (b : Builds e n f) (p : Y → X)
    (le : n ≤ m) (matchEnv : ∀ y, Keep n (e (p y)) (d y)) :
    Builds d m (fun y => f (p y)) := by
  intro k hk
  obtain ⟨c,r⟩ := b k (Nat.le_trans le hk)
  exact ⟨c,fun y s a => r (p y) s ((matchEnv y).trans (a.weaken le))⟩

theorem proj (h : i < n) : Builds e n (fun x => e x i) := by
  intro k hk
  refine ⟨copy i k,fun x s a => ?_⟩
  obtain ⟨t,r,w,v⟩ := copy_run s (Nat.lt_of_lt_of_le h hk)
  exact ⟨t,r,w,v.trans (a i h)⟩

theorem Builds.succ (b : Builds e n f) : Builds e n (fun x => f x + 1) := by
  intro k hk
  obtain ⟨c,r⟩ := b k hk
  refine ⟨c ;; inc k,fun x s a => ?_⟩
  obtain ⟨t,u,v,w⟩ := r x s a
  exact ⟨_,.seq u .inc,v.trans (fun _ h => away (Nat.ne_of_lt h)),by simp [w]⟩

theorem Builds.pred (b : Builds e n f) : Builds e n (fun x => f x - 1) := by
  intro k hk
  obtain ⟨c,r⟩ := b k hk
  refine ⟨c ;; dec k,fun x s a => ?_⟩
  obtain ⟨t,u,v,w⟩ := r x s a
  exact ⟨_,.seq u .dec,v.trans (fun _ h => away (Nat.ne_of_lt h)),by simp [w]⟩

theorem constant (m : Nat) : Builds e n (fun _ => m) := by
  induction m with
  | zero =>
    exact fun k _ => ⟨clear k,fun _ s _ =>
      ⟨_,clear_run k s,fun _ h => away (Nat.ne_of_lt h),here ..⟩⟩
  | succ _ ih => exact ih.succ

def extend (e : X → Store) (n k : Nat) (z : X × Nat × Nat × Store) : Store :=
  put (put (fun i => if i < n then e z.1 i else z.2.2.2 i) k z.2.1) (k+2) z.2.2.1

theorem Builds.lift (b : Builds e n f) {k : Nat} (h : n ≤ k) :
    Builds (extend e n k) (k+3) (fun z => f z.1) := by
  apply b.pull Prod.fst (by omega)
  intro z i hi
  simp [extend,put,hi,show i ≠ k by omega,show i ≠ k+2 by omega]

theorem acc (e : X → Store) (n k : Nat) :
    Builds (extend e n k) (k+3) (fun z => z.2.1) :=
  (proj (i := k) (by omega)).congr (by intro z; simp [extend,put])

theorem idx (e : X → Store) (n k : Nat) :
    Builds (extend e n k) (k+3) (fun z => z.2.2.1) :=
  (proj (i := k+2) (by omega)).congr (by intro z; simp [extend])

end


section
variable {X : Type u} {e : X → Store} {n k : Nat} {f g : X → Nat}

def turn (k : Nat) (c : Cmd) :=
  c ;; clear k ;; move (k+3) k ;; dec (k+1) ;; inc (k+2)

theorem turn_run {s t c} (r : Run c s t) (keep : Keep (k+3) s t) :
    ∃ u, Run (turn k c) s u ∧ Keep k s u ∧ u k = t (k+3) ∧
      u (k+1) = s (k+1) - 1 ∧ u (k+2) = s (k+2) + 1 := by
  refine ⟨_,.seq r (.seq (clear_run k t)
    (.seq (move_run (show k+3 ≠ k by omega) _) (.seq .dec .inc))),?_,?_,?_,?_⟩
  · intro l h
    simp [put,Nat.ne_of_lt h,show l ≠ k+1 by omega,show l ≠ k+2 by omega,
      show l ≠ k+3 by omega,keep l (by omega)]
  · simp [put]
  · simp [put,keep (k+1) (by omega)]
  · simp [put,keep (k+2) (by omega)]

/-- The step is required only on the actual iterations. This permits
iterating over valid elements without any out-of-range behavior. -/
abbrev Iter (g : X → Nat) := Σ x, Fin (g x) × Store

def inputAt (e : X → Store) (n k : Nat) (g : X → Nat)
    (v : X → Nat → Nat) (y : Iter g) : Store :=
  extend e n k (y.1,v y.1 y.2.1.val,y.2.1.val,y.2.2)

theorem bounded (v : X → Nat → Nat) (count : Builds e n g)
    (base : Builds e n (fun x => v x 0))
    (stepF : ∀ k ≥ n, Builds (inputAt e n k g v) (k+3)
      (fun z => v z.1 (z.2.1.val+1))) : Builds e n (fun x => v x (g x)) := by
  intro k hk
  obtain ⟨a,A⟩ := base k hk
  obtain ⟨b,B⟩ := count (k+1) (by omega)
  obtain ⟨c,C⟩ := stepF k hk (k+3) (Nat.le_refl _)
  let l := Cmd.loop (k+1) (turn k c)
  refine ⟨a ;; b ;; clear (k+2) ;; l,fun x s h => ?_⟩
  have work (m j : Nat) (u : Store) (mx : j+m = g x) (p : Keep n (e x) u)
      (accu : u k = v x j) (cnt : u (k+1) = m) (num : u (k+2) = j) :
      ∃ t, Run l u t ∧ Keep k u t ∧ t k = v x (j+m) := by
    induction m generalizing u j with
    | zero => exact ⟨u,.stop cnt,fun _ _ => rfl,accu⟩
    | succ m ih =>
      let y : Iter g := ⟨x,⟨j,by omega⟩,u⟩
      have good : Keep (k+3) (inputAt e n k g v y) u := by
        unfold inputAt y
        intro i _
        by_cases f : i = k+2
        · subst i; simp [extend,num]
        by_cases g : i = k
        · subst i; simp [extend,put,accu]
        simp only [extend,away f,away g]
        split
        · exact p i (by assumption)
        · rfl
      obtain ⟨t,r,w,z⟩ := C y _ good
      obtain ⟨d,y,keep,res,ct,no⟩ := turn_run r w
      obtain ⟨o,R,H,Z⟩ := ih (j+1) d (by omega) (p.trans (keep.weaken hk))
        (res.trans z) (by omega) (by omega)
      exact ⟨o,.again (by omega) y R,keep.trans H,by rw [Z]; congr 1; omega⟩
  obtain ⟨u,r,w,y⟩ := A x s h
  obtain ⟨t,R,W,Y⟩ := B x u (h.trans (w.weaken hk))
  have K : Keep (k+2) t (put t (k+2) 0) := fun _ h => away (Nat.ne_of_lt h)
  have old := w.trans ((W.weaken (by omega : k ≤ k+1)).trans (K.weaken (by omega)))
  obtain ⟨z,Z,P,Q⟩ := work (g x) 0 _ (by omega) (h.trans (old.weaken hk))
    (by simp [put,W k (by omega),y]) (by simp [put,Y]) (here ..)
  exact ⟨z,.seq r (.seq R (.seq (clear_run ..) Z)),old.trans P,by simpa using Q⟩

/-- Primitive recursion with parameters. The step gets access to
the previous value, the current iteration number and all parameters. -/
theorem recursion (v : X → Nat → Nat) (F : X → Nat → Nat → Nat)
    (base : Builds e n (fun x => v x 0))
    (stepF : ∀ k ≥ n, Builds (extend e n k) (k+3) (fun z => F z.1 z.2.1 z.2.2.1))
    (eq : ∀ x j, v x (j+1) = F x (v x j) j)
    (count : Builds e n g) : Builds e n (fun x => v x (g x)) := by
  apply bounded v count base
  intro k hk
  let p := fun y : Iter g => (y.1,v y.1 y.2.1.val,y.2.1.val,y.2.2)
  apply ((stepF k hk).pull (d := inputAt e n k g v) p
    (Nat.le_refl _) (by intros; intro i _; rfl)).congr
  exact fun y => (eq y.1 y.2.1.val).symm

theorem Builds.add (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => f x + g x) :=
  recursion (fun x j => f x + j) (fun _ z _ => z+1) a
    (fun k _ => (acc e n k).succ) (fun _ _ => rfl) b

theorem Builds.sub (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => f x - g x) :=
  recursion (fun x j => f x - j) (fun _ z _ => z-1) a
    (fun k _ => (acc e n k).pred) (by intros; omega) b

theorem Builds.max (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => max (f x) (g x)) :=
  ((a.sub b).add b).congr (by intro; omega)

theorem Builds.mul (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => f x * g x) :=
  recursion (fun x j => f x * j) (fun x z _ => z + f x) (constant 0)
    (fun k h => (acc e n k).add (a.lift h)) (fun _ _ => Nat.mul_succ ..) b

theorem Builds.pow (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => f x ^ g x) :=
  recursion (fun x j => f x ^ j) (fun x z _ => z * f x) (constant 1)
    (fun k h => (acc e n k).mul (a.lift h)) (fun _ _ => Nat.pow_succ ..) b

theorem Builds.parity (a : Builds e n f) :
    Builds e n (fun x => f x % 2) :=
  recursion (fun _ j => j%2) (fun _ z _ => 1-z) (constant 0)
    (fun k _ => (constant 1).sub (acc e n k)) (by intros; omega) a

theorem Builds.half (a : Builds e n f) :
    Builds e n (fun x => f x / 2) :=
  recursion (fun _ j => j/2) (fun _ z i => z+i%2) (constant 0)
    (fun k _ => (acc e n k).add (idx e n k).parity) (by intros; omega) a

open Index Index.Factor Index.Factor.Optimized

theorem Builds.evens (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => evens (f x) (g x)) := by
  refine recursion (fun x j =>
    ((List.range j).filter (fun i => (f x+i)%2 == 0)).length)
    (fun x z i => z + (1 - (f x+i)%2)) (constant 0)
    (fun k h => (acc e n k).add ((constant 1).sub
      (((a.lift h).add (idx e n k)).parity))) ?_ b.succ
  intro x i
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases h : (f x + i) % 2 = 0
  · simp [h]
  · have one : (f x + i) % 2 = 1 := by omega
    simp [one]

theorem Builds.states {d : X → Nat} (q : Builds e n f) (c : Builds e n g) (i : Builds e n d) :
    Builds e n (fun x => states (f x) (g x) (d x)) :=
  q.mul (c.succ.pow i)

theorem Builds.labels {d : X → Nat} (q : Builds e n f) (c : Builds e n g) (i : Builds e n d) :
    Builds e n (fun x => labels (f x) (g x) (d x)) := by
  refine recursion (fun x => Optimized.labels (f x) (g x))
    (fun x z j => slots (Optimized.states (f x) (g x) (j+1)) * z)
    (constant 1) ?_ (fun _ _ => rfl) i
  intro k hk
  have r := (q.lift hk).states (c.lift hk) (idx e n k).succ
  exact (r.mul ((constant 2).pow r).pred).mul (acc e n k)

theorem Builds.threshold (m : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => Sharp.threshold (f x) (g x)) :=
  (constant 3).mul ((((b.add (constant 4)).pow (m.mul m.succ)).succ.pow m).pred)

theorem Builds.corrected {d : X → Nat} (r : Builds e n f) (p : Builds e n g)
    (a : Builds e n d) :
    Builds e n (fun x => correction (f x) (g x) (d x)) := by
  have h := (constant 1).max a
  have R := (((constant 4).mul r).succ.mul h).add (constant 2)
  exact h.max (((constant 2).mul (R.pow p)).add (constant 2))

end


/-- The pc is presented as a natural for convenience. This bound
certifies that the control of every program is finite. -/
def target : Op → Nat
  | .onBlank _ j | .goto j => j
  | _ => 0

def bound (p : List Op) := max p.length ((0 :: p.map target).max (by simp))

theorem bounded_pc {n} {p : List Op} {a b : Nat × Bank n}
    (h : step p a = some b) : b.1 ≤ bound p := by
  obtain ⟨o,fetch,rfl⟩ := Option.map_eq_some_iff.mp h
  have fall : a.1+1 ≤ bound p :=
    Nat.le_trans (List.getElem?_eq_some_iff.mp fetch).choose (Nat.le_max_left ..)
  have jump : target o ≤ bound p := by
    refine Nat.le_trans ?_ (Nat.le_max_right ..)
    apply List.le_max_of_mem
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_getElem? fetch))
  cases o <;> simp only [Op.act,target] at * <;> try assumption
  split
  · split <;> assumption
  · assumption

theorem finite_control {n} {p : List Op} {a b : Nat × Bank n}
    (h : Reaches p a b) (init : a.1 ≤ bound p) : b.1 ≤ bound p := by
  induction h with
  | refl => exact init
  | cons e _ ih => exact ih (bounded_pc e)

def input {X : Type u} (e : X → Store) (k : Nat) (x : X) : Store :=
  fun i => if i < k then e x i else 0

/-- Input on tapes 0 to k-1. Halt with the input intact and output on
tape k. Higher tapes start blank and need not be cleared on return. -/
def Computes {X : Type u} (e : X → Store) (k : Nat) (f : X → Nat) :=
  ∃ (n : Nat) (_ : k < n) (p : List Op), ∀ x, ∃ t : Store,
    Keep k (e x) t ∧ t k = f x ∧
    Reaches p (0,encode n (input e k x)) (p.length,encode n t) ∧
    step p (p.length,encode n t) = none

theorem Builds.machine {X : Type u} {e : X → Store} {n : Nat} {f : X → Nat}
    (b : Builds e n f) : Computes e n f := by
  obtain ⟨c,r⟩ := b n (Nat.le_refl _)
  let m := Nat.max (n+1) (width c)
  refine ⟨m,Nat.le_max_left ..,code 0 c,fun x => ?_⟩
  have init : Keep n (e x) (input e n x) := fun _ h => by simp [input,h]
  obtain ⟨t,a,d,out⟩ := r x _ init
  refine ⟨t,init.trans d,out,?_,by simp [step]⟩
  simpa using compiled a m (Nat.le_max_right ..) [] []

open Index Index.Factor Index.Factor.Optimized

def gameData (G : Game) : Store
  | 0 => G.states
  | 1 => G.colors
  | 2 => G.lo
  | _ => G.width

theorem memory : Computes gameData 4 (fun G => (Optimized.bound G).memory) := by
  have p (i : Nat) (h : i < 4) := proj (e := gameData) h
  exact ((p 0 (by decide)).labels (p 1 (by decide))
    ((p 2 (by decide)).evens (p 3 (by decide)))).succ.machine


/-- Ten input dimensions in order. The first four describe the
factor game. The next three describe the word table. The last three
describe the joint tree test. -/
def dims (G : Game) (p : Fin G.states) (X : Aut G.letters) : Store :=
  let W := (Word.tester G (0 : Fin (Cost.size G))).tabulate (Word.letters G (Cost.size G))
  let F := Limit.joint (rootCost Sharp.words.adapt G p).tabulate (guard X)
  fun
  | 0 => G.states
  | 1 => G.colors
  | 2 => G.lo
  | 3 => G.width
  | 4 => W.states
  | 5 => Sharp.B.top W
  | 6 => W.counters
  | 7 => F.vertices.elems.length
  | 8 => F.moves.elems.length
  | _ => F.ns

def cap (s : Store) :=
  let v := s 7 * 2^s 9
  let e := v * (s 8 * (2 * 2^s 9))
  let b := Limit.memory e * v
  let m := 2 ^ (s 4 * ((s 5 + 1) * 3^s 6) * s 4)
  correction (states (s 0) (s 1) (evens (s 2) (s 3))) (s 1 / 2)
    (Sharp.threshold m b)

theorem cap_eq (G : Game) (p : Fin G.states) (X : Aut G.letters) :
    cap (dims G p X) = gameThreshold G p X := rfl

theorem cap_builds : Builds id 10 cap := by
  have p (i : Nat) (h : i < 10) := proj (e := (id : Store → Store)) h
  have pow := (constant 2).pow (p 9 (by decide))
  have v := (p 7 (by decide)).mul pow
  have e := v.mul ((p 8 (by decide)).mul ((constant 2).mul pow))
  have twoE := (constant 2).pow e
  have b := ((twoE.pow twoE).mul twoE).mul v
  have w := (p 5 (by decide)).succ.mul ((constant 3).pow (p 6 (by decide)))
  have a := p 4 (by decide)
  have m := (constant 2).pow ((a.mul w).mul a)
  have r := (p 0 (by decide)).states (p 1 (by decide))
    ((p 2 (by decide)).evens (p 3 (by decide)))
  exact r.corrected (p 1 (by decide)).half (m.threshold b)

theorem cap_machine : Computes id 10 cap := cap_builds.machine

def outputSize (s : Store) :=
  let q := s 0
  let c := s 1
  let w := s 3
  q * (q*q) * (w+1) * 2 * 2 * (4*(cap s+1)+1) ^ (c*(w+1))

theorem size_machine : Computes id 10 outputSize := by
  have p (i : Nat) (h : i < 10) := proj (e := (id : Store → Store)) h
  have q := p 0 (by decide)
  have c := p 1 (by decide)
  have w := (p 3 (by decide)).succ
  have small := (((q.mul (q.mul q)).mul w).mul (constant 2)).mul (constant 2)
  exact (small.mul (((constant 4).mul cap_builds.succ).succ.pow (c.mul w))).machine

theorem outputSize_eq (C : Complement) {l : Nat} (X Y : Aut l) (lo w : Nat) :
    outputSize (dims ((C.build Y).game lo w) (C.start Y) X) =
      (C.direct X Y lo w).states := (C.direct_size X Y lo w).symm


/-! List implementation for the transition lookup on input tables. -/
def pair (a b : Nat) := (a+b)^2 + (a+1)

theorem pair_bounds (a b : Nat) : a < pair a b ∧ b < pair a b := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) (a+b)
  unfold pair
  omega

theorem pair_order {a b c d : Nat} (h : a+b < c+d) : pair a b < pair c d := by
  have t := Nat.pow_le_pow_left (show a+b+1 ≤ c+d from h) 2
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at t
  unfold pair
  rw [Nat.pow_two (a+b)]
  omega

theorem pair_eq {a b c d : Nat} : pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have e : a+b = c+d := by
      rcases Nat.lt_trichotomy (a+b) (c+d) with g|g|g
      · exact False.elim ((Nat.ne_of_lt (pair_order g)) h)
      · exact g
      · exact False.elim ((Nat.ne_of_lt (pair_order g)) h.symm)
    unfold pair at h
    rw [e] at h
    omega
  · rintro ⟨rfl,rfl⟩; rfl

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => total f j + f j

theorem total_zero (f : Nat → Nat) (n : Nat) :
    total f n = 0 ↔ ∀ i < n, f i = 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨h,g⟩ i l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
      · exact h i r
      · exact g
    · intro h
      exact ⟨fun i a => h i (by omega),h n (by omega)⟩

theorem total_single {f : Nat → Nat} {n i : Nat} (l : i < n)
    (u : ∀ j, j ≠ i → f j = 0) : total f n = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases h : i = n
    · subst n
      rw [(total_zero f i).mpr (fun j hj => u j (by omega)),Nat.zero_add]
    · rw [u n (Ne.symm h),Nat.add_zero,ih (by omega)]

def select (p : Nat → Nat → Nat) (z : Nat) :=
  total (fun a => total (fun b => if z = pair a b then p a b else 0) z) z

theorem select_pair (p : Nat → Nat → Nat) (a b : Nat) :
    select p (pair a b) = p a b := by
  unfold select
  rw [total_single (pair_bounds a b).1]
  · rw [total_single (pair_bounds a b).2]
    · simp
    · intro i h; simp [pair_eq,Ne.symm h]
  · intro i h
    apply (total_zero ..).mpr
    intro j _
    simp [pair_eq,Ne.symm h]

def head := select (fun a _ => a)
def tail := select (fun _ b => b)

section
variable {X : Type u} {e : X → Store} {n : Nat} {f g h : X → Nat}

theorem Builds.pair (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => pair (f x) (g x)) :=
  ((a.add b).pow (constant 2)).add a.succ

theorem Builds.ite (a : Builds e n f) (b : Builds e n g) (c : Builds e n h) :
    Builds e n (fun x => if f x = g x then h x else 0) := by
  apply (((constant 1).sub ((a.sub b).add (b.sub a))).mul c).congr
  intro x
  by_cases eq : f x = g x
  · simp [eq]
  · rw [ite_eq_right eq,show 1 - (f x - g x + (g x - f x)) = 0 by omega, Nat.zero_mul]

theorem summation (p : X → Nat → Nat) (a : Builds e n f)
    (b : ∀ k ≥ n, Builds (extend e n k) (k+3) (fun z => p z.1 z.2.2.1)) :
    Builds e n (fun x => total (p x) (f x)) :=
  recursion (fun x => total (p x)) (fun x z i => z + p x i) (constant 0)
    (fun k h => (acc e n k).add (b k h)) (fun _ _ => rfl) a

theorem Builds.head (a : Builds e n f) : Builds e n (fun x => head (f x)) := by
  unfold Pilot.head select
  apply summation _ a
  intro k hk
  apply summation _ (a.lift hk)
  intro j hj
  have i := (idx e n k).lift hj
  exact ((a.lift hk).lift hj).ite (i.pair (idx _ _ j)) i

theorem Builds.tail (a : Builds e n f) : Builds e n (fun x => tail (f x)) := by
  unfold Pilot.tail select
  apply summation _ a
  intro k hk
  apply summation _ (a.lift hk)
  intro j hj
  have i := (idx e n k).lift hj
  exact ((a.lift hk).lift hj).ite (i.pair (idx _ _ j)) (idx _ _ j)

end


def pack : List Nat → Nat
  | [] => 0
  | x :: xs => pair (x+1) (pack xs)

theorem len_le (xs : List Nat) : xs.length ≤ pack xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs h =>
    simp only [List.length_cons,pack]
    have := (pair_bounds (x+1) (pack xs)).2
    omega

def drop (z : Nat) : Nat → Nat
  | 0 => z
  | j+1 => tail (drop z j)

theorem drop_succ (z i : Nat) : drop z (i+1) = drop (tail z) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg tail ih

theorem drop_zero (i : Nat) : drop 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [drop_succ]; exact ih

theorem at_list (q : Nat) (xs : List Nat) (n : Nat) (h : xs.length ≤ n) :
    (∀ i < n, head (drop (pack xs) i) ≠ q+1) ↔ q ∉ xs := by
  induction xs generalizing n with
  | nil => simp [pack,drop_zero,head,select,total]
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have t := ih n (by simpa using h)
      have hd : head (pack (x :: xs)) = x + 1 := select_pair ..
      have tl : tail (pack (x :: xs)) = pack xs := select_pair ..
      simp only [List.mem_cons,not_or]
      constructor
      · intro w
        refine ⟨?_,t.mp ?_⟩
        · intro e; subst x; exact w 0 (by omega) hd
        · intro j l
          have a := w (j+1) (by omega)
          rwa [drop_succ,tl] at a
      · rintro ⟨f,g⟩ (_|j) hj
        · rw [drop,hd]
          omega
        · rw [drop_succ,tl]
          exact t.mpr g j (by omega)

def lookup (z q : Nat) :=
  let t := total (fun i => if head (drop z i) = q+1 then 1 else 0) z
  1 - (1 - t)

theorem lookup_eq (xs : List Nat) (q : Nat) :
    lookup (pack xs) q = (decide (q ∈ xs)).toNat := by
  have eq : total (fun i => if head (drop (pack xs) i) = q+1 then 1 else 0) (pack xs) = 0
      ↔ q ∉ xs := by
    rw [total_zero]
    simpa using at_list q xs (pack xs) (len_le xs)
  unfold lookup
  dsimp only
  by_cases h : q ∈ xs
  · rw [decide_eq_true h]
    have z := mt eq.mp (fun f => f h)
    change _ = 1
    omega
  · rw [eq.mpr h,decide_eq_false h]; rfl

section
variable {X : Type u} {e : X → Store} {n : Nat} {f g : X → Nat}

theorem Builds.drop (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => drop (f x) (g x)) :=
  recursion (fun x j => Pilot.drop (f x) j) (fun _ z _ => Pilot.tail z) a
    (fun k _ => (acc e n k).tail) (fun _ _ => rfl) b

theorem Builds.lookup (a : Builds e n f) (b : Builds e n g) :
    Builds e n (fun x => lookup (f x) (g x)) := by
  unfold Pilot.lookup
  apply (constant 1).sub
  apply (constant 1).sub
  apply summation _ a
  intro k hk
  exact ((a.lift hk).drop (idx e n k)).head.ite (b.succ.lift hk) (constant 1)

end


section
variable {l n : Nat}

def tuple (z : Fin n × Fin l × Fin n × Fin n) :=
  pair z.1.val (pair z.2.1.val (pair z.2.2.1.val z.2.2.2.val))

theorem tuple_eq {a b : Fin n × Fin l × Fin n × Fin n} :
    tuple a = tuple b ↔ a = b := by
  rcases a with ⟨q,a,x,y⟩
  rcases b with ⟨r,b,u,v⟩
  simp [tuple,pair_eq,Fin.val_inj]

def table (A : Table l) :=
  pair l (pair A.states (pair (pack (A.initial.map Fin.val))
    (pair (pack A.priority.toList) (pack (A.transitions.map tuple)))))

def priority (z i : Nat) := head (drop z i) - 1

theorem priority_eq (xs : List Nat) (i : Nat) (h : i < xs.length) :
    priority (pack xs) i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp [priority,pack,drop,head,select_pair]
    | succ i =>
      rw [priority,drop_succ,pack,tail,select_pair]
      exact ih i (by simpa using h)

def alph (s : Store) := head (s 0)
def card (s : Store) := head (tail (s 0))
def init (s : Store) := lookup (head (tail (tail (s 0)))) (s 1)
def color (s : Store) := priority (head (tail (tail (tail (s 0))))) (s 1)
def delta (s : Store) :=
  lookup (tail (tail (tail (tail (s 0))))) (pair (s 1) (pair (s 2) (pair (s 3) (s 4))))

theorem table_machines :
    Computes id 1 alph ∧ Computes id 1 card ∧ Computes id 2 init ∧
    Computes id 2 color ∧ Computes id 5 delta := by
  have p (n i : Nat) (h : i < n) := proj (e := (id : Store → Store)) h
  have a := (p 1 0 (by decide))
  have b := (p 2 0 (by decide)).tail.tail
  have q := p 2 1 (by decide)
  have t := (p 5 0 (by decide)).tail.tail.tail.tail
  have u := (p 5 1 (by decide)).pair
    ((p 5 2 (by decide)).pair ((p 5 3 (by decide)).pair (p 5 4 (by decide))))
  exact ⟨a.head.machine,a.tail.head.machine,(b.head.lookup q).machine,
    ((b.tail.head.drop q).head.pred).machine,(t.lookup u).machine⟩

theorem table_spec (s : Store) (A : Table l) (h : s 0 = table A) :
    alph s = l ∧ card s = A.read.states ∧
    ∀ q : Fin A.states, s 1 = q.val →
      init s = (A.read.initial q).toNat ∧ color s = A.read.priority q ∧
      ∀ (a : Fin l) (x y : Fin A.states), s 2 = a.val → s 3 = x.val → s 4 = y.val →
        delta s = (A.read.delta a q x y).toNat := by
  simp only [alph,card,init,color,delta,h,table,head,tail,select_pair,lookup_eq,Table.read]
  refine ⟨trivial,trivial,?_⟩
  intro q hq
  rw [hq]
  refine ⟨?_,?_,?_⟩
  · simp [List.mem_map,Fin.val_inj]
  · have lq : q.val < A.priority.toList.length := by simp
    rw [priority_eq _ _ lq,Vector.getElem_toList]
    rfl
  · intro a x y ha hx hy
    rw [ha,hx,hy]
    change (decide (tuple (q,a,x,y) ∈ A.transitions.map tuple)).toNat = _
    simp [List.mem_map,tuple_eq]
end


theorem pack_inj {x y : List Nat} (h : pack x = pack y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons a b =>
      have := (pair_bounds (a+1) (pack b)).1
      rw [pack,pack] at h
      omega
  | cons a x ih =>
    cases y with
    | nil =>
      have := (pair_bounds (a+1) (pack x)).1
      rw [pack,pack] at h
      omega
    | cons b y =>
      rw [pack,pack,pair_eq] at h
      rw [ih h.2,Nat.succ.inj h.1]

theorem table_inj {l : Nat} {A B : Table l} (h : table A = table B) : A = B := by
  rcases A with ⟨n,i,p,t⟩
  rcases B with ⟨m,j,q,u⟩
  simp only [table,pair_eq] at h
  obtain ⟨_,rfl,iEq,pEq,tEq⟩ := h
  have eq {α : Type} {f : α → Nat} {a b : List α}
      (inj : ∀ x y, f x = f y ↔ x = y) (same : pack (a.map f) = pack (b.map f)) : a = b := by
    have r := pack_inj same
    clear same
    induction a generalizing b with
    | nil => simpa using r.symm
    | cons a l ih =>
      cases b with
      | nil => simp at r
      | cons b m =>
        simp only [List.map_cons,List.cons.injEq,inj] at r
        rw [r.1,ih r.2]
  have pq : p = q := by
    have e := pack_inj pEq
    apply Vector.ext; intro k hk; have r := congrArg (fun z => z[k]?) e; simpa [List.getElem?_eq_getElem,hk] using r
  rw [pq,eq (fun _ _ => Fin.val_inj) iEq,eq (fun _ _ => tuple_eq) tEq]

end Pilot

#print axioms Pilot.finite_control
#print axioms Pilot.memory
#print axioms Pilot.cap_machine
#print axioms Pilot.cap_eq
#print axioms Pilot.size_machine
#print axioms Pilot.outputSize_eq
#print axioms Pilot.table_machines
#print axioms Pilot.table_spec
#print axioms Pilot.table_inj

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Pilot.finite_control, ``Pilot.memory, ``Pilot.cap_machine, ``Pilot.cap_eq,
                ``Pilot.size_machine, ``Pilot.outputSize_eq, ``Pilot.table_machines,
                ``Pilot.table_spec, ``Pilot.table_inj] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
