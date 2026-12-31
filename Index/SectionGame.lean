import Index.HitGame

/-!
The lower game of a section. One finite description works for every
predecessor set and every raw value. A letter records the original letter
and three membership masks, for the current address and its two children.
-/
namespace Index.HitGame.Section
open Factor

private def pair {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m*n) :=
  ⟨j.val + n*i.val, by
    have := Nat.mul_le_mul_left n i.isLt
    rw [Nat.mul_succ, Nat.mul_comm n m] at this
    omega⟩

private def unpair {m n : Nat} (k : Fin (m*n)) : Fin m × Fin n :=
  have hn : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt k.isLt)
  (⟨k.val/n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩, ⟨k.val%n,Nat.mod_lt _ hn⟩)

private theorem unpack {m n : Nat} (i : Fin m) (j : Fin n) :
    unpair (pair i j) = (i,j) := by
  have hn := Nat.zero_lt_of_lt j.isLt
  apply Prod.ext <;> apply Fin.ext <;>
    simp [pair, unpair, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

private theorem repack {m n : Nat} (k : Fin (m*n)) :
    pair (unpair k).1 (unpair k).2 = k := by
  apply Fin.ext
  exact Nat.mod_add_div k.val n

private noncomputable def mask : (n : Nat) → (Fin n → Prop) → Fin (2^n)
  | 0, _ => ⟨0, by simp⟩
  | n+1, f => by
    classical
    apply Fin.cast (Nat.pow_succ 2 n).symm
    exact pair (mask n (fun i => f i.succ)) (if f 0 then 1 else 0)

private def bit : (n : Nat) → Fin (2^n) → Fin n → Bool
  | 0, _, i => Fin.elim0 i
  | n+1, k, i =>
    let p : Fin (2^n) × Fin 2 := unpair (Fin.cast (Nat.pow_succ 2 n) k)
    Fin.cases (p.2 == 1) (bit n p.1) i

private theorem read_bit {n : Nat} (f : Fin n → Prop) (i : Fin n) :
    bit n (mask n f) i = true ↔ f i := by
  classical
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [mask, bit]
    induction i using Fin.cases with
    | zero => simp [unpack]
    | succ i => simp [unpack,ih]

abbrev count (G : Game) := G.states * (G.colors+1)
abbrev State (G : Game) := Fin (count G)
abbrev Pending (G : Game) := Option (Fin G.colors)

variable {G : Game} {K d : Nat}

def augment (q : Fin G.states) (u : Pending G) : State G :=
  pair q (match u with | none => 0 | some v => v.succ)

def split (q : State G) : Fin G.states × Pending G :=
  let p : Fin G.states × Fin (G.colors+1) := unpair q
  (p.1, Fin.cases none some p.2)

@[simp] theorem split_augment (q : Fin G.states) (u : Pending G) :
    split (G := G) (augment (G := G) q u) = (q,u) := by
  cases u <;> simp [split, augment, unpack]

@[simp] theorem augment_split (q : State G) :
    augment (G := G) (split (G := G) q).1 (split (G := G) q).2 = q := by
  have key (u : Fin (G.colors+1)) :
      (match (Fin.cases none some u : Pending G) with
       | none => (0 : Fin (G.colors+1))
       | some v => v.succ) = u := by
    cases u using Fin.cases <;> simp
  simp only [augment,split,key,repack]

private abbrev letters (G : Game) :=
  G.letters * (2^count G * (2^count G * 2^count G))

private def read (k : Fin (letters G)) :
    Fin G.letters × (State G → Bool) × (Bool → State G → Bool) :=
  let p := unpair (m := G.letters) (n := 2^count G * (2^count G * 2^count G)) k
  let a := unpair (m := 2^count G) (n := 2^count G * 2^count G) p.2
  let b := unpair (m := 2^count G) (n := 2^count G) a.2
  (p.1, bit _ a.1, fun l => bit _ (if l then b.2 else b.1))

private def step (k : Fin (letters G)) (q : State G) (a : Fin G.moves) (r : Reply G) :
    Bool × State G :=
  let l := (read (G := G) k).1
  let p := split (G := G) q
  let y := G.dest l p.1 a r
  (y.1, augment (G := G) y.2 (some (pendingMax p.2 (G.source l p.1 a))))

def game (G : Game) : Game where
  letters := letters G
  states := count G
  moves := G.moves
  replies := G.replies
  colors := G.colors
  lo := G.lo
  width := G.width - 1
  enabled k q a := (read (G := G) k).2.1 q &&
    G.enabled (read (G := G) k).1 (split (G := G) q).1 a
  source k q a := G.source (read (G := G) k).1 (split (G := G) q).1 a
  listed k q a r :=
    let y := step (G := G) k q a r
    G.listed (read (G := G) k).1 (split (G := G) q).1 a r &&
      (read (G := G) k).2.2 y.1 y.2
  dest := step (G := G)

variable (t : Tree G) (b : Nat) (A : Family G K d) (z : Fin (K^d))

def place (x : Pos G) (u : Pending G) : Pos (game G) := (x.1, augment (G := G) x.2 u)

def config (x : Pos (game G)) : Config G K d :=
  let p := split (G := G) x.2
  ⟨(x.1,p.1),p.2,z⟩

@[simp] theorem config_place (x : Pos G) (u : Pending G) :
    config z (place x u) = (⟨x,u,z⟩ : Config G K d) := by
  simp [config,place]

@[simp] theorem place_config (x : Pos (game G)) :
    place (config (G := G) z x).pos (config (G := G) z x).pending = x := by
  exact Prod.ext rfl (augment_split (G := G) x.2)

theorem place_inj {x y : Pos G} {u v : Pending G} :
    place x u = place y v ↔ x = y ∧ u = v := by
  constructor
  · intro h
    have e := congrArg (fun p : Pos (game G) => split (G := G) p.2) h
    simp only [place,split_augment,Prod.mk.injEq] at e
    exact ⟨Prod.ext (congrArg (fun p : Pos (game G) => p.1) h) e.1,e.2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private def mem (l : Addr) (q : State G) : Prop :=
  losing t b A (config z (l,q))

noncomputable def tree : Tree (game G) := fun l =>
  pair (t l) (pair (mask _ (mem t b A z l))
    (pair (mask _ (mem t b A z (l ++ [false]))) (mask _ (mem t b A z (l ++ [true])))))

private theorem read_tree (l : Addr) :
    read (G := G) (tree t b A z l) =
      (t l, bit _ (mask _ (mem t b A z l)),
        fun v => bit _ (mask _ (mem t b A z (l ++ [v])))) := by
  simp only [tree, read, unpack]
  exact congrArg (fun f => (t l, bit _ (mask _ (mem t b A z l)),f))
    (funext fun v => by cases v <;> rfl)


def up (a : Offer (game G)) : Offer G :=
  (a.1, ⟨a.2.val, Nat.lt_of_lt_of_le a.2.isLt
    (Nat.succ_le_succ (Nat.sub_le G.width 1))⟩)

def down (a : Offer G) : Offer (game G) :=
  (a.1,⟨min a.2.val (G.width-1),Nat.lt_succ_of_le (Nat.min_le_right ..)⟩)

theorem low (hw : 0 < G.width) (a : Offer (game G)) : ¬top (up a) := by
  have ha : a.2.val < G.width - 1 + 1 := a.2.isLt
  change a.2.val ≠ G.width
  omega

@[simp] theorem down_up (a : Offer (game G)) : down (up a) = a := by
  have ha : a.2.val < G.width - 1 + 1 := a.2.isLt
  exact Prod.ext rfl (Fin.ext (Nat.min_eq_left (by omega : a.2.val ≤ G.width-1)))

theorem up_down {a : Offer G} (ha : ¬top a) : up (down a) = a := by
  unfold top at ha
  exact Prod.ext rfl (Fin.ext (Nat.min_eq_left (by omega : a.2.val ≤ G.width-1)))

def advance (x : Pos G) (u : Pending G) (a : Offer G) (r : Reply G) : Config G K d :=
  ⟨nextPos t x a r,some (pendingMax u (src t x a)),z⟩

theorem enabled_iff (x : Pos G) (u : Pending G) (a : Offer (game G)) :
    enabled (tree t b A z) (place x u) a ↔
      losing t b A ⟨x,u,z⟩ ∧ enabled t x (up a) := by
  change ((read (G := G) (tree t b A z x.1)).2.1 (augment (G := G) x.2 u) &&
    G.enabled (read (G := G) (tree t b A z x.1)).1
      (split (G := G) (augment (G := G) x.2 u)).1 a.1) = true ↔ _
  simp only [read_tree,split_augment,Bool.and_eq_true,read_bit]
  simp [mem,config,enabled,up]

theorem next_eq (x : Pos G) (u : Pending G) (a : Offer (game G)) (r : Reply G) :
    nextPos (tree t b A z) (place x u) a r =
      place (nextPos t x (up a) r) (some (pendingMax u (src t x (up a)))) := by
  simp [nextPos,game,step,place,read_tree,src,up]

theorem listed_iff (x : Pos G) (u : Pending G) (a : Offer (game G)) (r : Reply G) :
    listed (tree t b A z) (place x u) a r ↔
      listed t x (up a) r ∧ losing t b A (advance t z x u (up a) r) := by
  simp [listed,game,step,place,read_tree,read_bit,mem,config,advance,nextPos,src,up]

def project (s : Step (game G)) : Step G :=
  ((s.1.1,(split (G := G) s.1.2).1),up s.2.1,s.2.2)

theorem project_place (x : Pos G) (u : Pending G) (a : Offer (game G)) (r : Reply G) :
    project (G := G) (place x u,a,r) = (x,up a,r) := by simp [project,place]

theorem src_eq (s : Step (game G)) :
    source (tree t b A z) s = source t (project s) := by
  simp [source,game,project,up,read_tree]

theorem target_eq (s : Step (game G)) : target (project s) = target s := rfl
end Index.HitGame.Section
