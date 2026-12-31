import Index.Payment.Compress
/-! Project individual steps of the binary minimum strategy to
round transitions. Bad visits and marks correspond exactly. -/
namespace Index.Payment.Binary
variable {N K : Nat}

abbrev MinLane (N K : Nat) := Lane (minimumController N) K
abbrev Point (N K : Nat) := Node (State N K) (Fin (N+1))

def minimum (N K : Nat) : Strategy (State N K) (Fin (N+1)) where
  init := (minimumController N).initial
  choose _ s _ m := match s.1 with
    | .ask i => (minimumController N).pay [] m (i.val+1)
    | _ => false
  update _ s _ m e := match s.1 with
    | .answer i => (minimumController N).update [] m (i.val+1) e.dir false
    | .mark => if e.dest then (minimumController N).initial else m
    | _ => m

def entry (a : Address) (s : Stage N) (u : Bool) (x : MinLane N K) : Point N K :=
  ⟨a,(s,Register.value x.config.1),u,x.config.2,x.charge⟩

def due (x : MinLane N K) (i : Fin N) := x.charge + bit (x.pay (i.val+1))

def charged (a : Address) (x : MinLane N K) (i : Fin N) : Point N K :=
  ⟨a,(.answer i,Register.value x.config.1),x.pay (i.val+1),x.config.2,due x i⟩

def pending (a : Address) (x : MinLane N K) (i : Fin N) (y : Bool) : Point N K :=
  ⟨a,(.mark,Register.value ((i.val+1,y)::x.config.1)),false,
    (minimumController N).update x.config.1 x.config.2 (i.val+1) y false,due x i⟩

inductive Sim : Point N K → MinLane N K → Prop
  | offer (a x i) : Sim (entry a (.offer i) false x) x
  | ask (a x i) : Sim (entry a (.ask i) false x) x
  | answer (a x i) : Sim (charged a x i) x
  | mark (a x i y) (l : Legal (minimumController N) x.config (i.val+1) y)
      (u : BeforeSink K x.config.1 (i.val+1) y) : Sim (pending a x i y) x
  | join (a x z) : Sim (entry a .join z x) x
  | sink (a r m q x) (le : q ≤ N) : Sim ⟨a,(.sink,r),false,m,q⟩ x

theorem due_le (x : MinLane N K) (i : Fin N) : due x i ≤ N :=
  minimum_payments_bound N K _ _ x.reaches (i.val+1) true ⟨by omega,i.isLt,fun _ => rfl⟩

theorem Sim.safe (h : 0 < N) {p : Point N K} {x : MinLane N K} (s : Sim p x) :
    p.charge ≤ N := by
  have bound : x.charge ≤ N := Nat.le_trans (Nat.le_add_right ..) (due_le x ⟨0,h⟩)
  cases s with
  | answer _ _ i | mark _ _ i => exact due_le _ i
  | sink _ _ _ _ _ le => exact le
  | _ => exact bound

variable (h : 0 < N)
theorem project {p : Point N K} {x : MinLane N K} (s : Sim p x) (b : Bool) :
    let t := play (board h K) (minimum N K) p b
    ∃ y : MinLane N K, Sim t y ∧
      Path (minimumController N) K (color (board h K) t) y.live x.live := by
  cases s with
  | offer a x i =>
    by_cases last : i.val+1 = N
    · simp only [play,board,entry,last,decide_true,Bool.or_true,child,ite_true,minimum]
      exact ⟨x,.ask _ _ _,.empty _⟩
    · have lt : i.val+1 < N := by omega
      cases b
      · simp only [play,board,entry,child,minimum,lt,dite_true,last,decide_false,
          Bool.false_eq_true,ite_false,Bool.false_or]
        exact ⟨x,.offer _ _ _,.empty _⟩
      · exact ⟨x,.ask _ _ _,.empty _⟩
  | ask a x i =>
    simp only [play,board,child,entry,minimum,ite_true]
    generalize e : (minimumController N).pay [] x.config.2 (i.val+1) = pay
    have d : x.pay (i.val+1) = pay := e
    have eq := Sim.answer (false::a) x i
    unfold charged due at eq
    rw [d] at eq
    cases pay <;> exact ⟨x,eq,.empty _⟩
  | answer a x i =>
    let y := x.pay (i.val+1) || b
    have leg : Legal (minimumController N) x.config (i.val+1) y := by
      refine ⟨by omega,i.isLt,?_⟩
      intro hp
      change x.pay (i.val+1) = true at hp
      simp [y,hp]
    have reg := Register.step_correct x.reaches i y
    simp only [play,board,charged,child,Bool.false_eq_true,ite_false,minimum]
    split at reg
    · rename_i live
      rw [reg]
      exact ⟨x,.mark _ _ i y leg live,.empty _⟩
    · rw [reg]
      exact ⟨x,.sink _ _ _ _ _ (due_le x i),.empty _⟩
  | mark a x i y l u =>
    let z := x.advance (i.val+1) y b l u
    have move : Edge (minimumController N) K b z.live x.live := .round l u rfl
    have path := Path.cons move (.empty _)
    rw [Bool.or_false] at path
    refine ⟨z,?_,?_⟩
    · have join := Sim.join (false::a) z b
      cases b <;> exact join
    · exact path
  | join a x z => exact ⟨x,.offer _ _ _,.empty _⟩
  | sink a r m q x le => exact ⟨x,.sink _ _ _ _ _ le,.empty _⟩


theorem projection {p t : Point N K} {x : MinLane N K} {m}
    (s : Sim p x) (w : Walk (board h K) (minimum N K) p t m) :
    ∃ y : MinLane N K, Sim t y ∧ Path (minimumController N) K m y.live x.live := by
  induction w with
  | nil => exact ⟨_,s,.empty _⟩
  | snoc _ b ih =>
    obtain ⟨_,u,f⟩ := ih
    obtain ⟨_,v,g⟩ := project h u b
    exact ⟨_,v,path_append _ f g⟩

theorem aligned {p : Point N K} (r : Reached (board h K) (minimum N K) p) :
    ∃ x, Sim p x := by
  obtain ⟨_,w⟩ := r
  let root : MinLane N K := ⟨([], (minimumController N).initial),0,.root⟩
  obtain ⟨x,s,_⟩ := projection h (Sim.offer [] root ⟨0,h⟩) w
  exact ⟨x,s⟩

theorem upper (K : Nat) : Wins (board h K) (minimum N K) N := by
  constructor
  · intro p r
    obtain ⟨_,s⟩ := aligned h r
    exact s.safe h
  rintro ⟨a,r,w⟩
  obtain ⟨x,s⟩ := aligned h r
  let X := fun i => {x // Sim (a i) x}
  obtain ⟨f,_,edges⟩ := chain (X := X) ⟨x,s⟩
    (R := fun _ u v => Marked (minimumController N) K v.val.live u.val.live) (by
      intro i u
      obtain ⟨y,g,e⟩ := projection h u.property (w i)
      exact ⟨⟨y,g⟩,e⟩)
  exact minimum_coBuchi N K (infinitelyMarked_execution ⟨fun i => (f i).val.live,edges⟩)

/-- One finite generator emits the entire binary arena. The peak-K
lower bound allows both address-dependent choices and updates. -/
theorem binary_tradeoff (N K : Nat) (pos : 0 < N) :
    ∃ (Q : Type) (_ : Listing Q) (G : Board Q),
      (∃ S : Strategy Q (Fin (N+1)), Wins G S N) ∧
      ∀ (M : Type) (T : Strategy Q M) (code : M → Fin N), Function.Injective code →
        ¬ Wins G T K :=
  ⟨_,regular N K,board pos K,⟨_,upper pos K⟩,fun _ T => lower pos T⟩

end Index.Payment.Binary
