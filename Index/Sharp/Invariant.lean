import Index.Sharp.Local

/-! Lift a concrete execution one layer at a time. At each step either
the witness block grows with the lower engine unchanged or one true
lower step consumes an entire interval. -/
namespace Index.Sharp.Engine
open Layer
variable {X : Type} {A : Alg X} {k r h : Nat} {W : Mode A k}
variable (D : Engine A)

abbrev Top (r : Nat) := (D.layer (r+1)).State

def below (a : D.Top r) (B : Block A (r+1)) : D.State :=
  ⟨B.cut 0,a.q.2,fun c => a.v (.inr c)⟩

structure Rep (W : Mode A k) (h : Nat) (a : D.Top r) (B : Block A (r+1)) : Prop where
  time : a.time = B.cut B.n
  ctrl : a.q.1 = B.ctrl
  count : ∀ c, a.v (.inl c) = B.val c
  pend : W.Pending B h
  lower : D.Reach W r (emitBound A k h) (D.below a B)

def Change (W : Mode A k) (h : Nat) (a b : D.Top r) (p : Nat)
    (B T : Block A (r+1)) : Prop :=
  (D.below b T = D.below a B ∧ p ≤ 1 ∧ B.Prefix T ∧ T.n = B.n + 1 ∧
    (T.Signal (D.total (D.below a B).q) ↔ p = 1)) ∨
  ∃ q, D.Edge W r (emitBound A k h) (D.below a B) (D.below b T) q ∧ p = q + 2

theorem initial (W : Mode A k) (r h : Nat) :
    D.Rep W h (D.layer (r+1)).init (Block.nil A (r+1) 0) :=
  ⟨rfl,(Block.ctrl_nil ..).symm,fun _ => rfl,Block.nil_pending ..,.init⟩

variable {D} {a b : D.Top r} {p : Nat} {B : Block A (r+1)}
variable {y : A.M} {u : D.Move}

theorem Rep.stay (z : D.Rep W h a B)
    (lt : a.time < b.time) (le : A.rank y ≤ r+1) (g : W.Good a.time b.time y h)
    (allow : W.Accepts True (u = D.select (r+1) k a.q y a.v))
    (q : b.q = (D.drive a.q y u none).1)
    (v : ∀ c, b.v c = advance ((D.drive a.q y u none).2.2 c) (a.v c))
    (pr : p = (D.drive a.q y u none).2.1)
    (stay : emit A (r+1) a.q.1 y u.1 = none) :
    ∃ T, D.Rep W h b T ∧ D.Change W h a b p B T := by
  rw [z.time] at lt g
  rw [z.ctrl] at stay
  have eq := B.keep_eq stay
  let T := B.push b.time y lt le eq
  have pre := B.push_prefix b.time y lt le eq
  have next := B.keep z.pend lt le g stay (allow.imp id (fun e => by
    rw [e]
    change press A k (fun c => a.v (.inl c)) = _
    rw [funext z.count]))
  have q2 : b.q.2 = a.q.2 := by rw [q]; rfl
  have v2 (c : D.C) : b.v (.inr c) = a.v (.inr c) := v (.inr c)
  have lower : D.below b T = D.below a B := by
    unfold below
    rw [← pre.cut (Nat.zero_le B.n), q2, funext v2]
  change p = flag A (D.total a.q.2) a.q.1 y at pr
  rw [z.ctrl] at pr
  refine ⟨T,⟨(B.push_cut b.time y lt le eq).symm,?_,?_,next,lower.symm ▸ z.lower⟩,
    Or.inl ⟨lower,?_,pre,rfl,?_⟩⟩
  · have eq1 : b.q.1 = update A a.q.1 y := congrArg Prod.fst q
    rw [eq1,z.ctrl]
    exact (B.push_ctrl b.time y lt le eq).symm
  · intro c
    have eq1 : b.v (.inl c) = advance (tick A a.q.1 y c) (a.v (.inl c)) := v (.inl c)
    rw [eq1,z.ctrl,z.count]
    exact (B.push_val b.time y lt le eq c).symm
  · rw [pr]
    unfold flag
    split
    · omega
    split <;> omega
  · rw [pr]
    exact B.push_signal b.time y lt le eq _


theorem Rep.send (z : D.Rep W h a B)
    (lt : a.time < b.time) (le : A.rank y ≤ r+1) (g : W.Good a.time b.time y h)
    {w : A.M} {c : Option (Key A)}
    (allow : W.Accepts
      (∀ i, (D.drive a.q y u (some (w,c))).2.2 i = .checkReset → k < a.v i)
      (u = D.select (r+1) k a.q y a.v))
    (q : b.q = (D.drive a.q y u (some (w,c))).1)
    (v : ∀ i, b.v i = advance ((D.drive a.q y u (some (w,c))).2.2 i) (a.v i))
    (pr : p = (D.drive a.q y u (some (w,c))).2.1)
    (send : emit A (r+1) a.q.1 y u.1 = some (w,c)) :
    ∃ T, D.Rep W h b T ∧ D.Change W h a b p B T := by
  rw [z.time] at lt g
  have sent := send
  rw [z.ctrl] at sent
  have ⟨less,ok⟩ := B.emitted z.pend lt le g sent (allow.imp (by
    intro guard i eq
    rw [← z.count]
    apply guard (.inl i)
    change clear A c i = _
    simp [clear,eq]) (fun _ => trivial))
  let T := Block.nil A (r+1) b.time
  have down : D.Edge W r (emitBound A k h) (D.below a B) (D.below b T)
      (D.step a.q.2 w u.2).2.1 := by
    refine ⟨w,u.2,Nat.lt_of_le_of_lt (B.le (Nat.zero_le _) (Nat.le_refl _)) lt,
      Nat.le_of_lt_succ less,ok,allow.imp ?_ ?_,?_,fun i => v (.inr i),rfl⟩
    · exact fun guard i => guard (.inr i)
    · intro sel
      rw [sel] at send ⊢
      change emit A (r+1) a.q.1 y (press A k (fun i => a.v (.inl i))) = _ at send
      unfold select
      dsimp only
      rw [send]
      rfl
    · unfold below
      rw [q]
      rfl
  refine ⟨T,⟨rfl,?_,?_,Block.nil_pending ..,.next z.lower down⟩,Or.inr ⟨_,down,pr⟩⟩
  · rw [q]
    exact (Block.ctrl_nil ..).symm
  · intro i
    erw [v]
    change advance (clear A c i) _ = 0
    unfold clear
    split <;> rfl

theorem Rep.next (z : D.Rep W h a B) (edge : (D.layer (r+1)).Edge W (r+1) h a b p) :
    ∃ T, D.Rep W h b T ∧ D.Change W h a b p B T := by
  obtain ⟨y,u,lt,le,g,allow,q,v,pr⟩ := edge
  change W.Accepts (∀ c, (D.run (r+1) a.q y u).2.2 c = _ → _) (u = D.select _ _ _ _ _) at allow
  change b.q = (D.run (r+1) a.q y u).1 at q
  change ∀ c, b.v c = advance ((D.run (r+1) a.q y u).2.2 c) _ at v
  change p = (D.run (r+1) a.q y u).2.1 at pr
  unfold run at allow q v pr
  generalize e : emit A (r+1) a.q.1 y u.1 = o at allow q v pr
  cases o with
  | none => exact z.stay lt le g (allow.imp (fun _ => trivial) id) q v pr e
  | some a =>
    obtain ⟨w,c⟩ := a
    exact z.send lt le g allow q v pr e

end Index.Sharp.Engine
