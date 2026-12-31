import Index.Payment.Binary
/-! Contract an arbitrary edge-updating strategy at round boundaries.
Shorter offers have shorter codes. Neither private bit occurs in the
address used at the next boundary. -/
namespace Index.Payment.Binary
variable {N K : Nat} {M : Type}

def addr : Public → Address
  | [] => []
  | (d,y)::w => false :: false :: y :: false :: true ::
      (List.replicate (d-1) false ++ addr w)

def idx (h : 0 < N) (i : Nat) : Fin N := if a : i < N then ⟨i,a⟩ else ⟨0,h⟩

@[simp] theorem idx_eq (h : 0 < N) (i : Fin N) : idx h i.val = i := by
  simp [idx]

variable (h : 0 < N) (T : Strategy (State N K) M)
def pre (w : Public) (j : Nat) := List.replicate j false ++ addr w

def spell (w : Public) (m : M) : Nat → M
  | 0 => m
  | j+1 => T.update (pre w j) (.offer (idx h j),Register.value w) false
      (spell w m j) ⟨false,false,.skip⟩

def ready (w : Public) (m : M) (i : Fin N) :=
  T.update (pre w i.val) (.offer i,Register.value w) false
    (spell h T w m i.val) ⟨true,false,.skip⟩

def pays (w : Public) (m : M) (i : Fin N) :=
  T.choose (true :: pre w i.val) (.ask i,Register.value w) false (ready h T w m i)

def receipt (w : Public) (m : M) (i : Fin N) :=
  let p := pays h T w m i
  T.update (true :: pre w i.val) (.ask i,Register.value w) false
    (ready h T w m i) ⟨false,p,if p then .inc else .skip⟩

def after (w : Public) (m : M) (i : Fin N) (y : Bool) :=
  T.update (false :: true :: pre w i.val) (.answer i,Register.value w)
    (pays h T w m i) (receipt h T w m i) ⟨y,false,.skip⟩

def resume (w : Public) (m : M) (i : Fin N) (y z : Bool) :=
  let a := y :: false :: true :: pre w i.val
  let r := Register.value (K := K) ((i.val+1,y)::w)
  let t := T.update a (.mark,r) false (after h T w m i y)
    ⟨false,z,if z then .reset else .skip⟩
  T.update (false::a) (.join,r) z t ⟨false,false,.skip⟩

def contract : Controller N M where
  initial := T.init
  pay w m d := pays h T w m (idx h (d-1))
  update w m d := resume h T w m (idx h (d-1))

def atRound (K : Nat) (c : Config M) (q : Nat) : Node (State N K) M :=
  ⟨addr c.1,(initial h,Register.value c.1),false,c.2,q⟩

variable (c : Config M) (q : Nat)
theorem spelling (i : Fin N) :
    Walk (board h K) T (atRound h K c q)
      ⟨pre c.1 i.val,(.offer i,Register.value c.1),false,spell h T c.1 c.2 i.val,q⟩ false := by
  obtain ⟨j,hj⟩ := i
  induction j with
  | zero => exact .nil _
  | succ j ih =>
    have w := (ih (by omega)).snoc false
    simpa [play,action,board,child,color,show j+1 ≠ N by omega,
      show j+1 < N by omega,spell,idx,show j < N by omega,pre,List.replicate_succ] using w

theorem payment (i : Fin N) :
    Walk (board h K) T (atRound h K c q)
      ⟨false :: true :: pre c.1 i.val,(.answer i,Register.value c.1),
       pays h T c.1 c.2 i,receipt h T c.1 c.2 i,q+bit (pays h T c.1 c.2 i)⟩ false := by
  have a : Walk (board h K) T (atRound h K c q)
      ⟨true :: pre c.1 i.val,(.ask i,Register.value c.1),false,ready h T c.1 c.2 i,q⟩ false :=
    (spelling h T c q i).snoc true
  have b := a.snoc false
  simp only [play,board,child,color,Bool.false_or,ite_true] at b
  unfold receipt pays
  cases e : T.choose (true :: pre c.1 i.val) (.ask i,Register.value c.1) false
    (ready h T c.1 c.2 i) <;> rw [e] at b <;> exact b

theorem finish (reach : Reach (contract h T) K c q) (i : Fin N) (y z : Bool)
    (legal : Legal (contract h T) c (i.val+1) y)
    (live : BeforeSink K c.1 (i.val+1) y) :
    Walk (board h K) T (atRound h K c q)
      (atRound h K (next (contract h T) c (i.val+1) y z)
        (if z then 0 else q + bit ((contract h T).pay c.1 c.2 (i.val+1)))) z := by
  have force : (pays h T c.1 c.2 i || y) = y := by
    have pay := legal.2.2
    simp only [contract,Nat.add_sub_cancel,idx_eq] at pay
    cases e : pays h T c.1 c.2 i
    · rfl
    · rw [pay e]; rfl
  have reg := Register.step_correct reach i y
  unfold BeforeSink at live
  simp only [live,ite_true] at reg
  have w : Walk (board h K) T (atRound h K c q)
      ⟨y :: false :: true :: pre c.1 i.val,
       (.mark,Register.value ((i.val+1,y)::c.1)),false,after h T c.1 c.2 i y,
       q+bit (pays h T c.1 c.2 i)⟩ false := by
    have b := (payment h T c q i).snoc y
    simp only [play,board,child,color,Bool.false_eq_true,ite_false,force,reg,Bool.false_or] at b
    exact b
  simp only [next,contract,Nat.add_sub_cancel,idx_eq]
  cases z
  · exact (w.snoc false).snoc false
  · exact (w.snoc true).snoc false

theorem finish_any (reach : Reach (contract h T) K c q) {d y} (z : Bool)
    (legal : Legal (contract h T) c d y) (live : BeforeSink K c.1 d y) :
    Walk (board h K) T (atRound h K c q)
      (atRound h K (next (contract h T) c d y z)
        (if z then 0 else q + bit ((contract h T).pay c.1 c.2 d))) z := by
  cases d with
  | zero => exact False.elim ((Nat.lt_irrefl _) legal.1)
  | succ j => exact finish h T c q reach ⟨j,legal.2.1⟩ y z legal live

theorem boundary (r : Reach (contract h T) K c q) :
    Reached (board h K) T (atRound h K c q) := by
  induction r with
  | root => exact ⟨false,.nil _⟩
  | step z r legal live ih => exact ih.extend (finish_any h T _ _ r z legal live)

theorem liftPath {a b : Live (contract h T) K} {mark : Bool}
    (p : Path (contract h T) K mark b a) (r : Reach (contract h T) K a.val q) :
    ∃ q', Reach (contract h T) K b.val q' ∧
      Walk (board h K) T (atRound h K a.val q) (atRound h K b.val q') mark := by
  induction p generalizing q with
  | empty => exact ⟨_,r,.nil _⟩
  | @cons _ _ _ z _ edge _ ih =>
    cases edge with
    | round legal live eq =>
      have w := finish_any h T _ _ r z legal live
      have u := Reach.step z r legal live
      rw [← eq] at u w
      obtain ⟨k,g,v⟩ := ih _ u
      exact ⟨k,g,w.append v⟩


theorem chain {X : Nat → Type} (x : X 0) {R : ∀ i, X i → X (i+1) → Prop}
    (step : ∀ i a, ∃ b, R i a b) :
    ∃ f : ∀ i, X i, f 0 = x ∧ ∀ i, R i (f i) (f (i+1)) := by
  let f : ∀ i, X i := Nat.rec (motive := X) x fun i a => Classical.choose (step i a)
  exact ⟨f,rfl,fun i => Classical.choose_spec (step i (f i))⟩

theorem lower (code : M → Fin N) (inj : Function.Injective code) :
    ¬ Wins (board h K) T K := by
  intro win
  have peak : Peak (contract h T) K := by
    intro c q r d y l
    cases d with
    | zero => exact False.elim ((Nat.lt_irrefl _) l.1)
    | succ j =>
      have bound := win.1 _ ((boundary h T c q r).extend (payment h T c q ⟨j,l.2.1⟩))
      have e : idx h j = ⟨j,l.2.1⟩ := idx_eq h ⟨j,l.2.1⟩
      simp only [contract,Nat.add_sub_cancel,e]
      exact bound
  obtain ⟨a,p⟩ := no_winning_controller (contract h T) K code inj peak
  let X := fun i => {q // Reach (contract h T) K (a i).val q}
  let node := fun i (q : X i) => atRound h K (a i).val q.val
  obtain ⟨q,r⟩ := (a 0).property
  obtain ⟨f,_,edges⟩ := chain (X := X) ⟨q,r⟩
    (R := fun i u v => Walk (board h K) T (node i u) (node (i+1) v) true) (by
      intro i u
      obtain ⟨k,g,w⟩ := liftPath h T _ (p i) u.property
      exact ⟨⟨k,g⟩,w⟩)
  exact win.2 ⟨fun i => node i (f i),boundary h T _ _ (f 0).property,edges⟩

end Index.Payment.Binary
