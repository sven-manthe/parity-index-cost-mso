import Cost.ProjectionFallback

namespace Cost.Projection
open Index

namespace Arena
variable {L Y : Type}

def pull (A : Arena L) (f : Y → L) : Arena Y where
  Q := A.Q
  M := A.M
  states := A.states
  moves := A.moves
  eqQ := A.eqQ
  eqM := A.eqM
  start := A.start
  enabled y := A.enabled (f y)
  offered y := A.offered (f y)

theorem pull_iff (A : Arena L) (f : Y → L) (t : List Bool → Y) (b : Nat) :
    Nonempty ((A.pull f).Plan t b) ↔ Nonempty (A.Plan (fun a => f (t a)) b) := by
  constructor <;> rintro ⟨P⟩ <;> exact ⟨⟨P.S,P.pos,P.play,P.update,P.init,P.start,
    P.legal,P.step,P.fair⟩⟩

end Arena

namespace Choice
variable {L I : Type} [DecidableEq I] (ls : Listing I) (A : I → Arena L)

def sigmaListing {X : I → Type} (ls : Listing I) (F : ∀ i, Listing (X i)) : Listing (Sigma X) where
  elems := ls.elems.flatMap fun i => (F i).elems.map (Sigma.mk i)
  covers q := List.mem_flatMap.mpr ⟨q.1,ls.covers _,List.mem_map.mpr ⟨q.2,(F q.1).covers _,rfl⟩⟩

abbrev States := Option (Sigma fun i => (A i).Q)
abbrev Moves := Sigma fun i => (A i).M
abbrev Replies := Bool × States A × Cost.Op

def target {X : I → Type} (i : I) (q : Option (Sigma X)) : Option (X i) :=
  match q with
  | none => none
  | some ⟨j,q⟩ => if h : j = i then some (h ▸ q) else none

def origin (i : I) (q : States A) : Option (A i).Q :=
  match q with
  | none => some (A i).start
  | some q => target i (some q)

def tagged (i : I) (q : (A i).Q) : States A := some ⟨i,q⟩

@[simp] theorem target_tagged {X : I → Type} (i : I) (q : X i) :
    target i (some ⟨i,q⟩) = some q := by simp [target]

theorem target_extract {X : I → Type} {i : I} {q : Option (Sigma X)} {s : X i}
    (h : target i q = some s) : q = some ⟨i,s⟩ := by
  cases q with
  | none => cases h
  | some q =>
    obtain ⟨j,r⟩ := q
    change (if h : j = i then some (h ▸ r) else none) = some s at h
    split at h
    · rename_i eq
      subst j
      simp_all
    · contradiction

@[simp] theorem origin_root (i : I) : origin A i none = some (A i).start := rfl
@[simp] theorem origin_tagged (i : I) (q : (A i).Q) : origin A i (tagged A i q) = some q :=
  target_tagged (X := fun i => (A i).Q) i q

theorem origin_tag_eq {i j : I} {q : (A j).Q} (present : (origin A i (tagged A j q)).isSome) :
    i = j := by
  change (if h : j = i then some (h ▸ q) else none).isSome = true at present
  split at present
  · rename_i h
    exact h.symm
  · contradiction

def arena : Arena L :=
  letI : ∀ i, DecidableEq (A i).Q := fun i => (A i).eqQ
  letI : ∀ i, DecidableEq (A i).M := fun i => (A i).eqM
  { Q := States A
    M := Moves A
    states := (sigmaListing ls (fun i => (A i).states)).option
    moves := sigmaListing ls (fun i => (A i).moves)
    eqQ := inferInstance
    eqM := inferInstance
    start := none
    enabled := fun x q u => (origin A u.1 q).elim false (fun q' => (A u.1).enabled x q' u.2)
    offered := fun x q u (d,r,o) => (origin A u.1 q).elim false (fun q' =>
      (target u.1 r).elim false (fun r' => (A u.1).offered x q' u.2 (d,r',o))) }

def reply (i : I) (r : (A i).Reply) : Replies A := (r.1,tagged A i r.2.1,r.2.2)

theorem enabled_at {x : L} {q : States A} {i : I} {s : (A i).Q}
    (hq : origin A i q = some s) (m : (A i).M) :
    (arena ls A).enabled x q ⟨i,m⟩ = (A i).enabled x s m := by
  change (origin A i q).elim false _ = _
  rw [hq]
  rfl

theorem offered_at {x : L} {q : States A} {i : I} {s : (A i).Q}
    (hq : origin A i q = some s) (m : (A i).M) (r : (A i).Reply) :
    (arena ls A).offered x q ⟨i,m⟩ (reply A i r) = (A i).offered x s m r := by
  change (origin A i q).elim false _ = _
  rcases r with ⟨d,r,o⟩
  rw [hq]
  simp [tagged]

theorem offered_extract {x : L} {q : States A} {i : I} {s : (A i).Q}
    (hq : origin A i q = some s) {m : (A i).M} {r : Replies A}
    (h : (arena ls A).offered x q ⟨i,m⟩ r = true) :
    ∃ r' : (A i).Reply, r = reply A i r' ∧ (A i).offered x s m r' = true := by
  rcases r with ⟨d,r,o⟩
  change (origin A i q).elim false _ = true at h
  rw [hq] at h
  change (target i r).elim false (fun r' => (A i).offered x s m (d,r',o)) = true at h
  cases eq : target i r with
  | none => simp [eq] at h
  | some r' =>
    rw [eq] at h
    have rr := target_extract eq
    exact ⟨(d,r',o),by rw [rr]; rfl,h⟩

def embed (i : I) (root : Bool) (v : (A i).Vertex) : (arena ls A).Vertex :=
  ((v.1.1,if root then none else tagged A i v.1.2),v.2)

theorem advance_embed (i : I) (root : Bool) (v : (A i).Vertex) (r : (A i).Reply) :
    (arena ls A).advance (embed ls A i root v) (reply A i r) =
      embed ls A i false ((A i).advance v r) := rfl

variable {ls A}

theorem lift {i : I} {t : List Bool → L} {b : Nat} (P : (A i).Plan t b) :
    Nonempty ((arena ls A).Plan t b) := by
  let base (x : Option P.S) := x.getD P.init
  let pos (x : Option P.S) := embed ls A i x.isNone (P.pos (base x))
  let play (x : Option P.S) : Moves A := ⟨i,P.play (base x)⟩
  let move (r : Replies A) : (A i).Reply :=
    (r.1,(target i r.2.1).getD (A i).start,r.2.2)
  let update (x : Option P.S) (r : Replies A) := some (P.update (base x) (move r))
  have sourceAt (x : Option P.S) : origin A i (pos x).1.2 = some (P.pos (base x)).1.2 := by
    cases x with
    | none =>
      change some (A i).start = some (P.pos P.init).1.2
      rw [P.start]
    | some s => exact origin_tagged A i _
  have caseReply (x : Option P.S) (r : Replies A)
      (h : (arena ls A).offered (t (pos x).1.1) (pos x).1.2 (play x) r = true) :
      r = reply A i (move r) ∧ (A i).offered (t (P.pos (base x)).1.1)
        (P.pos (base x)).1.2 (P.play (base x)) (move r) = true := by
    obtain ⟨r',eq,h'⟩ := offered_extract ls A (sourceAt x) h
    subst r
    have eq : move (reply A i r') = r' := by
      rcases r' with ⟨d,q,o⟩
      change (d,(target (X := fun i => (A i).Q) i (some ⟨i,q⟩)).getD _,o) = _
      rw [target_tagged]
      rfl
    rw [eq]
    exact ⟨rfl,h'⟩
  refine ⟨{ S := Option P.S
            pos := pos
            play := play
            update := update
            init := none
            start := ?_
            legal := ?_
            step := ?_
            fair := ?_ }⟩
  · change embed ls A i true (P.pos P.init) = _
    rw [P.start]
    rfl
  · intro x
    have eq := enabled_at ls A (x := t (pos x).1.1) (sourceAt x) (P.play (base x))
    exact ⟨(P.legal (base x)).1,eq.trans (P.legal (base x)).2⟩
  · intro x r h
    obtain ⟨eq,ok⟩ := caseReply x r h
    change embed ls A i false (P.pos (P.update (base x) (move r))) =
      (arena ls A).advance (embed ls A i x.isNone (P.pos (base x))) r
    rw [P.step _ _ ok,← advance_embed,← eq]
  · intro s r all go
    exact P.fair (fun n => base (s n)) (fun n => move (r n))
      (fun n => (caseReply (s n) (r n) (all n)).2)
      (fun n => congrArg base (go n))

/-- After the initial move every reply stays in the selected component.
Recover a private plan of that component without assuming positionally
uniform choices in the given combined plan. -/
theorem project {t : List Bool → L} {b : Nat} (P : (arena ls A).Plan t b) :
    ∃ i, Nonempty ((A i).Plan t b) := by
  classical
  let i := (P.play P.init).1
  let G (x : P.S) := x = P.init ∨ ∃ q, (P.pos x).1.2 = tagged A i q
  let S := { x // G x }
  let init : S := ⟨P.init,.inl rfl⟩
  let state (x : S) := (origin A i (P.pos x.val).1.2).getD (A i).start
  let pos (x : S) : (A i).Vertex := (((P.pos x.val).1.1,state x),(P.pos x.val).2)
  have present (x : S) : origin A i (P.pos x.val).1.2 = some (state x) := by
    obtain root | ⟨q,tag⟩ := x.property
    · have h : (P.pos x.val).1.2 = none := by rw [root,P.start]; rfl
      unfold state
      rw [h,origin_root]
      rfl
    · unfold state
      rw [tag,origin_tagged]
      rfl
  have moveAt (x : S) : (P.play x.val).1 = i := by
    obtain root | ⟨q,tag⟩ := x.property
    · exact congrArg (fun x => (P.play x).1) root
    · have enabled := (P.legal x.val).2
      have someOrigin : (origin A (P.play x.val).1 (P.pos x.val).1.2).isSome := by
        cases eq : origin A (P.play x.val).1 (P.pos x.val).1.2
        · change (origin A (P.play x.val).1 (P.pos x.val).1.2).elim false _ = true at enabled
          simp [eq] at enabled
        · rfl
      rw [tag] at someOrigin
      exact origin_tag_eq A someOrigin
  let play (x : S) : (A i).M := moveAt x ▸ (P.play x.val).2
  have playEq (x : S) : P.play x.val = (⟨i,play x⟩ : Moves A) := by
    apply Sigma.ext (x := P.play x.val) (y := (⟨i,play x⟩ : Moves A)) (moveAt x)
    change HEq (P.play x.val).2 (play x)
    have castEq (j : I) (m : (A j).M) (e : j = i) : HEq m (e ▸ m : (A i).M) := by
      cases e
      rfl
    exact castEq _ _ (moveAt x)
  let legalReply (x : S) (r : (A i).Reply) :=
    (A i).offered (t (pos x).1.1) (pos x).1.2 (play x) r = true
  have offer (x : S) (r : (A i).Reply) (hr : legalReply x r) :
      (arena ls A).offered (t (P.pos x.val).1.1) (P.pos x.val).1.2 (P.play x.val)
        (reply A i r) = true := by
    rw [playEq,offered_at ls A (present x)]
    exact hr
  have next (x : S) (r : (A i).Reply) (hr : legalReply x r) :
      G (P.update x.val (reply A i r)) := by
    refine .inr ⟨r.2.1,?_⟩
    rw [P.step _ _ (offer x r hr)]
    rfl
  let update (x : S) (r : (A i).Reply) : S :=
    if h : legalReply x r then ⟨P.update x.val (reply A i r),next x r h⟩ else init
  have updateEq (x : S) (r : (A i).Reply) (h : legalReply x r) :
      (update x r).val = P.update x.val (reply A i r) := by
    simp [update,h]
  refine ⟨i,⟨{ S := S
               pos := pos
               play := play
               update := update
               init := init
               start := ?_
               legal := ?_
               step := ?_
               fair := ?_ }⟩⟩
  · have hs : P.pos init.val = (([],none),0) := P.start
    simp [pos,state,hs]
  · intro x
    have l := P.legal x.val
    rw [playEq,enabled_at ls A (present x)] at l
    exact l
  · intro x r hr
    change legalReply x r at hr
    have moves := P.step _ _ (offer x r hr)
    change (((P.pos (update x r).val).1.1,state (update x r)),(P.pos (update x r).val).2) = _
    have after : P.pos (update x r).val = (arena ls A).advance (P.pos x.val) (reply A i r) :=
      (congrArg P.pos (updateEq x r hr)).trans moves
    unfold state
    rw [after]
    change (((P.pos x.val).1.1 ++ [r.1],(origin A i (tagged A i r.2.1)).getD _),
      r.2.2.pack (P.pos x.val).2) = _
    rw [origin_tagged]
    rfl
  · intro x r legal succ
    exact P.fair (fun n => (x n).val) (fun n => reply A i (r n))
      (fun n => offer _ _ (legal n))
      (fun n => (congrArg Subtype.val (succ n)).trans (updateEq _ _ (legal n)))

theorem plans_iff {t : List Bool → L} {b : Nat} :
    Nonempty ((arena ls A).Plan t b) ↔ ∃ i, Nonempty ((A i).Plan t b) :=
  ⟨fun ⟨P⟩ => project P,fun ⟨_,⟨P⟩⟩ => lift P⟩

end Choice
end Cost.Projection
