import Index.Limit.Muller

/-! Extract a controller from a positive Muller test. On the finite
parity product restrict Eve to a single table. Positionality guarantees
a successful table. We compute its invariant by solving the restricted
game from each vertex. -/
namespace Index.Limit

def pick {X : Type} (L : Listing X) (p : X → Bool) (h : ∃ x, p x = true) :
    {x // p x = true} :=
  let w : L.elems.any p = true := List.any_eq_true.mpr (by
    obtain ⟨x,e⟩ := h; exact ⟨x,L.covers _,e⟩)
  let f : (L.elems.find? p).isSome := by simpa using w
  ⟨_,List.find?_some (Option.some_get f).symm⟩

namespace Monitor
variable (F : Arena)
abbrev Choice := (product F).V → F.U

def restrict (g : Choice F) : Pair.FiniteGame :=
  { product F with legal := fun v u => F.legal v.1 u && @decide (u = g v) (F.eqU _ _) }

theorem restricted (g : Choice F) (v : (product F).V) :
    (restrict F g).test v = true ↔ (restrict F g).game.win (restrict F g).game.ongoing v := by
  apply Pair.FiniteGame.test_iff
  apply Pair.Game.solved _ _ (fun _ => 2 * (symbols F).elems.length + 2)
  intro z u d _ _ i
  change score F z.2.2 < 2 * (symbols F).elems.length + 2
  have := List.length_filter_le z.2.2 (symbols F).elems
  unfold score; split <;> omega

theorem exists_choice (x : F.V) (h : test F x = true) :
    ∃ g : Choice F, (restrict F g).test (x,start F) = true := by
  classical
  obtain ⟨P⟩ := (product F).policy (fun _ => rfl) _ ((test_iff F x).mp h)
  let g : Choice F := fun v => if t : P.live v then P.choose v t else P.choose _ P.initial
  refine ⟨g,(restricted F g _).mpr ?_⟩
  let L := {v // P.live v}
  let R : (restrict F g).game.Plan (restrict F g).game.ongoing := {
    S := L
    pos := Subtype.val
    play := fun a => P.choose a.val a.property
    update := fun a d => ⟨_,P.closed _ a.property d⟩
    legal := fun a => Bool.and_eq_true_iff.mpr ⟨P.legal _ a.property,
      @decide_eq_true _ (F.eqU _ _) (by simp [g,a.property]; rfl)⟩
    done := fun _ _ f => f.elim
    step := fun _ _ _ => rfl
    inf := fun s d _ e => P.fair (fun i => (s i).val) (fun i => (s i).property)
      d (fun i => congrArg Subtype.val (e i))
  }
  exact ⟨R,⟨_,P.initial⟩,rfl⟩

variable (g : Choice F)

theorem forced (P : (restrict F g).game.Plan (restrict F g).game.ongoing) (s : P.S) :
    F.legal (P.pos s).1 (P.play s) = true ∧ P.play s = g (P.pos s) := by
  obtain ⟨l,e⟩ := Bool.and_eq_true_iff.mp (P.legal s)
  exact ⟨l,@of_decide_eq_true _ (F.eqU _ _) e⟩


abbrev Live := {v : (product F).V // (restrict F g).test v = true}

theorem follow (z : Live F g) :
    F.legal z.val.1 (g z.val) = true ∧
    ∀ d, (restrict F g).test ((product F).next z.val (g z.val) d) = true := by
  obtain ⟨P,s,e⟩ := (restricted F g _).mp z.property
  obtain ⟨l,u⟩ := forced F g P s
  rw [← e,← u]
  exact ⟨l,fun d => (restricted F g _).mpr ⟨P,P.update s d,P.step s d (fun a => a)⟩⟩

theorem fair (v : Nat → Live F g) (d : Nat → F.D)
    (step : ∀ i, (v (i+1)).val = (product F).next (v i).val (g (v i).val) (d i)) :
    F.Accept (fun i => (v i).val.1) (fun i => g (v i).val) d := by
  obtain ⟨P,s,e⟩ := (restricted F g _).mp (v 0).property
  let a := Nat.rec (motive := fun _ => P.S) s (fun i t => P.update t (d i))
  have eq (i : Nat) : P.pos (a i) = (v i).val := by
    induction i with
    | zero => exact e
    | succ i ih =>
      change P.pos (P.update (a i) (d i)) = _
      erw [P.step (a i) (d i) (fun h => h),(forced F g P (a i)).2,ih,step i]
      rfl
  have good := P.inf a d (fun _ f => f) (fun _ => rfl)
  rw [show (fun i => P.pos (a i)) = (fun i => (v i).val) from funext eq] at good
  exact (fair_iff (s := fun i => (v i).val.2) (fun i => congrArg Prod.snd (step i))).mp good

def controller (x : F.V) (p : (restrict F g).test (x,start F) = true) :
    F.Eve x :=
  let mapLive (v : (product F).V) : Live F g :=
    if h : (restrict F g).test v = true then ⟨v,h⟩ else ⟨_,p⟩
  { S := Live F g
    states := ⟨(product F).vertices.elems.map mapLive,fun a =>
      List.mem_map.mpr ⟨a.val,(product F).vertices.covers _,by simp [mapLive,a.property]⟩⟩
    start := ⟨_,p⟩
    pos := fun z => z.val.1
    play := fun z => g z.val
    update := fun z d => ⟨_,(follow F g z).2 d⟩
    init := rfl
    legal := fun z => (follow F g z).1
    step := fun _ _ => rfl
    fair := fun v d _ e => fair F g v d (fun i => congrArg Subtype.val (e i)) }

def extract (x : F.V) (h : test F x = true) :
    (H : F.Eve x) × DecidableEq H.S :=
  let G := product F
  letI : DecidableEq G.V := G.eq
  let q := pick (G.vertices.func F.moves) (fun g => (restrict F g).test (x,start F))
    (exists_choice F x h)
  ⟨controller F q.val x q.property,inferInstanceAs (DecidableEq (Live F q.val))⟩

end Monitor
end Index.Limit
