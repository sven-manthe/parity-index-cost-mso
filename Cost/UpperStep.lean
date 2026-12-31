import Cost.UpperCharge

namespace Cost.Upper
open Row Index.Round
variable {α : Type} {T : Tree α} {m : Nat}
variable (A : ∀ r, Live T r → Nonempty (Plan T m r))

/-- The selected moves with the control update attached to each actual reply.
The side mark and its effective index remain explicit even at a stop. -/
inductive LinkAt (T : Tree α) (X : Deco) (m : Nat) :
    Loc → Nat → Op → Loc → Nat → Prop
  | enter {r a p e s} (test : X r = .test p e) :
      LinkAt T X m (.row r a) s .skip (.digit r 0 a false) s
  | more {r h a f p e u o s} (test : X r = .test p e) (lt : h < p)
      (move : Main false False a f (decide (h < s)) u o) :
      LinkAt T X m (.digit r h a f) s o (.digit r (h+1) u (f || !decide (h < s)))
        (afterMain m s o)
  | main {r p a f e u o s} (test : X r = .test p e)
      (move : Main true (Exc T X r p e) a f (decide (p < s)) u o) :
      LinkAt T X m (.digit r p a f) s o (.row (r ++ [e]) u) (afterMain m s o)
  | side {r h a f p e y u o s d} (test : X r = .test p e) (le : h ≤ p)
      (move : Side a f (decide (h < s)) y o)
      (valid : Valid T r ⟨y,h⟩) (eff : Effective T r ⟨y,h⟩ d) :
      LinkAt T X m (.digit r h a f) s o (dest T r ⟨y,h⟩ u) (afterSide m s d y o)

def Link (x : State A) (o : Op) (y : State A) :=
  LinkAt T (decoration A) m x.loc x.control o y.loc y.control

theorem State.reply (x : State A) {o l}
    (act : Step T (decoration A) x.loc (higher x.loc x.control) o l) :
    ∃ y : State A, y.loc = l ∧ y.charge = o.act x.charge ∧ Link A x o y := by
  obtain ⟨loc,s,z,g⟩ := x
  dsimp only at act
  cases act with
  | enter ht =>
    obtain ⟨hr,hs,hb⟩ := g
    refine ⟨⟨_,s,z,.digit hr hs hb (Nat.zero_le _) (by simp)⟩,rfl,rfl,?_⟩
    exact .enter ht
  | @more r h a f _ p e u _ ht lt move =>
    cases g
    rename_i hr hp hs hf hb
    have hc := test_column A hr ht
    have bound := main_credit (p := p) (Nat.le_of_lt lt) (by simp [Nat.ne_of_lt lt])
      hf move (by simpa only [hc] using hb)
    have nextBound : afterMain m s o ≤ m := by
      cases o <;> simp [afterMain,hs]
    have pos : h+1 ≤ (assign A r hr).column := by omega
    refine ⟨⟨_,afterMain m s o,o.act z,.digit hr nextBound ?_ pos (more_frozen hf move)⟩,rfl,rfl,?_⟩
    · simpa only [hc] using bound
    · exact .more ht lt move
  | @main r p a f _ e u _ ht move =>
    cases g
    rename_i hr hp hs hf hb
    have hc := test_column A hr ht
    obtain ⟨hn,hh,eq⟩ := main_assignment A hr ht
    have hd : (assign A (r ++ [e]) hn).column = p := by
      rw [eq]
      exact hc
    have bound := main_credit (p := p) (Nat.le_refl p) (by simp)
      hf move (by simpa only [hc] using hb)
    have nextBound : afterMain m s o ≤ m := by
      cases o <;> simp [afterMain,hs]
    refine ⟨⟨_,afterMain m s o,o.act z,.row hn nextBound ?_⟩,rfl,rfl,?_⟩
    · simpa only [hd] using bound
    · exact .main ht move
  | @side r h a f _ p e y u _ ht le move =>
    cases g
    rename_i hr hp hs hf hb
    have hc := test_column A hr ht
    have valid := side_valid A hr ht le hf move
    obtain ⟨d,hd⟩ := effective_exists (T := T) r ⟨y,h⟩
    obtain ⟨hs',credit'⟩ := side_credit le hs hf move hd (by simpa only [hc] using hb)
    have good : Good A (dest T r ⟨y,h⟩ u) (afterSide m s d y o) (o.act z) := by
      unfold dest
      split
      · exact .halt (by omega)
      · rename_i cont
        exact .row (.next hr valid cont) hs' (by unfold credit; omega)
    exact ⟨⟨_,_,_,good⟩,rfl,rfl,.side ht le move valid hd⟩

end Cost.Upper
