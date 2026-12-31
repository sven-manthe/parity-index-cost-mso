import Cost.DomainPreimagePaths

/-! Glue the chosen fragments into one output run. A bad branch
must traverse infinitely many active contexts, contradicting parity
of the incoming records. -/
namespace Index.Domain.Encoding.Preimage
open Factor Lower
open Factor.Odd (pref pref_succ)
variable {k l : Nat} (M : Map k l) (A : Aut l) (a w : Nat)

/-- The transition provides one operation on the two child pieces.
At padding nodes the input to the operation is immaterial. -/
structure Local (c : Fin k) (x : State A w) (r : Bool → State A w) where
  op : (Bool → Piece A) → Piece A
  label : ∀ s, labels A (op s) = M.out c (fun d => labels A (s d))
  root : ∀ s, x.active → Above A x.q (op s)
  safe : ∀ s n, x.active → (∀ d, (r d).active → Above A (r d).q (s d)) →
    (∀ d, (r d).active → Safe A (s d) n) → Safe A (op s) (n+1)
  same : ∀ n s t, (∀ d, Same n (s d) (t d)) → Same (n+1) (op s) (op t)
  trace : ∀ p δ u s, x.active → Bad A p δ → Visits δ u → below p u = op s →
    (∃ d, Visits δ (u ++ path (M.frame c) d)) ∧
    ∀ d, (r d).active ∧ below (op s) (path (M.frame c) d) = s d ∧
      sweep (pr A (op s)) (path (M.frame c) d) = color A a w (r d)

theorem local_step {c x r} (h : Step M A a w c x r) : Nonempty (Local M A a w c x r) := by
  unfold Step at h
  cases e : halt M c with
  | none =>
    rw [e] at h
    obtain ⟨B⟩ := box A (M.frame c) h.2.2
    exact ⟨⟨B.op,fun s => by rw [out,e]; exact B.label s,fun s _ => B.root s,
      fun s n _ root safe => B.safe s n (fun d => root d (h.2.1 d)) (fun d => safe d (h.2.1 d)),
      B.same,fun p δ u s _ bad visit eq =>
        ⟨B.follow p δ u s bad visit eq,fun d => ⟨h.2.1 d,B.recover s d,B.high s d⟩⟩⟩⟩
  | some F =>
    rw [e] at h
    have piece : ∃ t, labels A t = F.tree ∧ (x.active → Done A x.q t) := by
      cases act : x.active with
      | false => exact ⟨fun u => (F.tree u,x.q),rfl,by simp⟩
      | true =>
        obtain ⟨t,done,eq⟩ := fixed_done A (h.2 act)
        exact ⟨t,eq,fun _ => done⟩
    obtain ⟨t,eq,done⟩ := piece
    exact ⟨⟨fun _ => t,fun _ => by rw [out,e]; exact eq,fun _ ac => (done ac).1,
      fun _ _ ac _ _ => (done ac).2.1 _,fun _ _ _ _ => Same.ident _ _,
      fun _ _ _ _ ac bad v entry => (bad.avoid v (q := x.q) (entry.symm ▸ done ac)).elim⟩⟩

private theorem descend {T : Addr → Prop} (root : T [])
    (child : ∀ u, T u → ∃ d, T (u++[d])) : ∃ δ : Word.Ray, ∀ i, T (pref δ i) := by
  let V := {u // T u}
  obtain ⟨bit,step⟩ := Classical.axiomOfChoice (fun u : V => child u.val u.property)
  let seq := Nat.rec (motive := fun _ => V) ⟨[],root⟩ (fun _ u => ⟨_,step u⟩)
  let d (i) := bit (seq i)
  have e (i) : pref d i = (seq i).val := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pref_succ,ih]
  exact ⟨d,fun i => by rw [e]; exact (seq i).property⟩

variable (s : InputTree k) {r : Addr → State A w}

theorem write (run : Run M A a w s r) : ∃ t, M.Expands s t ∧ A.accepts t := by
  obtain ⟨start,q,init,m,mem⟩ := run.start
  obtain ⟨C,cPath,_,cLabel⟩ := table_pipe A mem
  let L (u : Addr) := Classical.choice (local_step M A a w (run.step u))
  let op (f : Family A) (u : Addr) := (L u).op (fun d => f (u++[d]))
  obtain ⟨g,eq⟩ := Lower.fixed (op := op) (fun _ => ((M.frame (s [])).label,q))
    (fun n f g h u => (L u).same n _ _ (fun d => h _))
  have root (u) (h : (r u).active) : Above A (r u).q (g u) := by
    rw [eq u]
    exact (L u).root _ h
  have safe (u) (h : (r u).active) (n) : Safe A (g u) n := by
    induction n generalizing u with
    | zero => intro v short; omega
    | succ n ih =>
      rw [eq u]
      exact (L u).safe _ n h (fun d => root _) (fun d => ih _)
  let p := C.fill (g [])
  have done : Done A q p := by
    refine ⟨C.root _ (root _ start),fun n => C.safe _ (root _ start) n (safe _ start n),?_⟩
    intro δ
    apply Classical.byContradiction
    intro no
    have bad : Bad A p δ := no
    let T (u : Addr) := (r u).active ∧ Visits δ (route M s u) ∧ below p (route M s u) = g u
    have first : T [] := by
      have v := C.follow p δ [] (g []) bad rfl rfl
      have z := C.recover (g [])
      rw [cPath] at v z
      exact ⟨start,v,z⟩
    have along (u) (h : T u) := (L u).trace p δ (route M s u) (fun d => g (u++[d]))
      h.1 bad h.2.1 (h.2.2.trans (eq u))
    obtain ⟨d,all⟩ := descend first (by
      intro u h
      obtain ⟨b,v⟩ := (along u h).1
      refine ⟨b,(along u h).2 b |>.1,?_,?_⟩
      · rwa [route_child]
      · rw [route_child,below_append,h.2.2,eq u]
        exact ((along u h).2 b).2.1)
    apply bad
    apply (records M s p d δ (fun i => color A a w (r (pref d i)))
      (fun i => (all i).2.1) ?_).mpr (run.fair d)
    intro i
    dsimp only
    rw [(all i).2.2,eq (pref d i),pref_succ]
    exact ((along _ (all i)).2 (d i)).2.2
  refine ⟨labels A p,⟨run.padded _ _ _ _,fun u => labels A (g u),cLabel _,?_⟩,?_⟩
  · intro u
    dsimp only
    rw [eq u]
    exact (L u).label _
  · have acc := done_iff.mp done
    have rt : (p []).2 = q := done.1
    exact ⟨Prod.snd ∘ p,⟨by simpa [rt] using init,acc.1.2⟩,acc.2⟩

end Index.Domain.Encoding.Preimage
