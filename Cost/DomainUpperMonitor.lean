import Index.Domain.Paths

/-! A parity check on selected edges. A run may wait at a node or
commit to an even ceiling there. Commitments pass to every selected
child. On a branch that eventually takes only selected edges, recurring
hits then certify max-even parity. In the wider interval, priority 3
enforces that branch hypothesis.

For completeness we start a commitment wherever the selected edges
give a unique infinite continuation and an even recurrent maximum
already bounds the tail. This needs only eventual uniqueness on each
branch being checked, without a common depth for different branches. -/
namespace Index.Domain.Upper
open Factor Round
open Factor.Odd (pref pref_succ)

abbrev Edges := Addr → Bool → Bool

def UniqueTail (K : Edges) (d : Word.Ray) :=
  Eventually fun i => ∀ b, K (pref d i) b = true ↔ b = d i

def Bound (p : Nat) (c : Option Nat) :=
  ∀ e, c = some e → e % 2 = 0 ∧ p ≤ e

def Pass (c c' : Option Nat) :=
  ∀ e, c = some e → c' = some e

def paint (wide incoming : Bool) (p : Nat) (c : Option Nat) : Nat :=
  if wide && !incoming then 3 else if c = some p then 2 else 1

private def Stable (K : Edges) (p : Addr → Nat) (u : Addr) (e : Nat) :=
  e % 2 = 0 ∧ ∃ f : Nat → Addr, f 0 = u ∧
    (∀ i, ∃ b, K (f i) b ∧ ∀ a, K (f i) a → f (i+1) = f i ++ [a]) ∧
    (∀ i, p (f i) ≤ e) ∧ Often (fun i => p (f i) = e)

variable {K : Edges} {p : Addr → Nat} {u : Addr} {e : Nat}

private theorem stable_shift (h : Stable K p u e) (b : Bool) (step : K u b) :
    Stable K p (u++[b]) e := by
  obtain ⟨even,f,root,along,small,often⟩ := h
  obtain ⟨_,_,next⟩ := along 0
  refine ⟨even,fun i => f (i+1),?_,fun i => along _,fun i => small _,?_⟩
  · dsimp only
    rw [next b (by rwa [root]),root]
  · intro j
    obtain ⟨i,hi,hit⟩ := often (j+1)
    exact ⟨i-1,by omega,by simpa [show i-1+1 = i by omega] using hit⟩

private theorem stable_le {e' : Nat} (h : Stable K p u e) (h' : Stable K p u e') :
    e ≤ e' := by
  obtain ⟨_,f,root,along,_,often⟩ := h
  obtain ⟨_,g,start,steps,small,_⟩ := h'
  have eq (i) : f i = g i := by
    induction i with
    | zero => exact root.trans start.symm
    | succ i ih =>
      obtain ⟨b,hb,next⟩ := along i
      obtain ⟨_,_,more⟩ := steps i
      rw [next b hb,more b (ih ▸ hb),ih]
  obtain ⟨i,_,hit⟩ := often 0
  rw [← hit,eq]
  exact small _

/-- Represent each chosen ceiling by a state of the original automaton.
No bound on its numerical priority is needed. -/
theorem commitments {S : Type} (priority : S → Nat) (q : Addr → S) (K : Edges) :
    ∃ c : Addr → Option S,
      (∀ u, Bound (priority (q u)) ((c u).map priority)) ∧
      (∀ u b, K u b → Pass ((c u).map priority) ((c (u++[b])).map priority)) ∧
      ∀ d : Word.Ray, UniqueTail K d → MaxEven (fun i => priority (q (pref d i))) →
        Often (fun i => (c (pref d i)).map priority = some (priority (q (pref d i)))) := by
  let p u := priority (q u)
  have pick (u) : ∃ c : Option S, ∀ e, c.map priority = some e ↔ Stable K p u e := by
    by_cases h : ∃ e, Stable K p u e
    · obtain ⟨e,he⟩ := h
      obtain ⟨f,_,_,_,often⟩ := he.2
      obtain ⟨i,_,hit⟩ := often 0
      refine ⟨some (q (f i)),fun e' => ?_⟩
      change some (p (f i)) = some e' ↔ _
      rw [hit,Option.some.injEq]
      exact ⟨fun eq => eq ▸ he,fun he' => Nat.le_antisymm (stable_le he he') (stable_le he' he)⟩
    · exact ⟨none,fun e => iff_of_false (by simp) (fun he => h ⟨e,he⟩)⟩
  obtain ⟨c,spec⟩ := Classical.axiomOfChoice pick
  refine ⟨c,?_,?_,?_⟩
  · intro u e a
    obtain ⟨even,f,root,_,small,_⟩ := (spec u e).mp a
    exact ⟨even,by rw [← root]; exact small 0⟩
  · intro u b ok e a
    exact (spec _ _).mpr (stable_shift ((spec u e).mp a) b ok)
  · rintro d ⟨N,unique⟩ ⟨e,even,often,M,small⟩ j
    obtain ⟨k,hk,hit⟩ := often (max j (max N M))
    refine ⟨k,by omega,(spec _ _).mpr ?_⟩
    dsimp only at hit
    rw [hit]
    refine ⟨even,fun i => pref d (k+i),rfl,?_,fun i => small _ (by omega),?_⟩
    · intro i
      have take := unique (k+i) (by omega)
      dsimp only
      refine ⟨_,(take _).mpr rfl,fun a ha => ?_⟩
      rw [(take a).mp ha,← Nat.add_assoc,pref_succ]
    · intro n
      obtain ⟨i,hi,hi'⟩ := often (k+n)
      exact ⟨i-k,by omega,by dsimp only; rw [Nat.add_sub_of_le (show k ≤ i by omega)]; exact hi'⟩

theorem paint_range (wide incoming : Bool) (v : Nat) (c : Option Nat) :
    1 ≤ paint wide incoming v c ∧ paint wide incoming v c ≤ 1 + (if wide then 2 else 1) := by
  cases wide <;> simp only [paint] <;> split <;> simp_all <;> split <;> omega

theorem paint_accept {wide : Bool} {v : Nat → Nat} {c : Nat → Option Nat} {k : Nat → Bool}
    (tail : Eventually (fun i => k (i+1) = true)) (hits : Often (fun i => c i = some (v i))) :
    MaxEven (fun i => paint wide (k i) (v i) (c i)) := by
  obtain ⟨N,ok⟩ := tail
  have good (i : Nat) (hi : N+1 ≤ i) : k i = true := by
    rw [show i = (i-1)+1 by omega]
    exact ok _ (by omega)
  refine ⟨2,rfl,?_,N+1,?_⟩
  · intro j
    obtain ⟨i,hi,hit⟩ := hits (max j (N+1))
    exact ⟨i,by omega,by simp [paint,good i (by omega),hit]⟩
  · intro i hi
    simp only [paint,good i hi,Bool.not_true,Bool.and_false,Bool.false_eq_true,↓reduceIte]
    split <;> omega

theorem paint_sound {wide : Bool} {v : Nat → Nat} {c : Nat → Option Nat} {k : Nat → Bool}
    (forced : wide = false → Eventually (fun i => k (i+1) = true))
    (bounds : ∀ i, Bound (v i) (c i))
    (steps : ∀ i, k (i+1) → Pass (c i) (c (i+1)))
    (fair : MaxEven (fun i => paint wide (k i) (v i) (c i))) : MaxEven v := by
  obtain ⟨e,even,often,N,small⟩ := fair
  have eq : e = 2 := by
    obtain ⟨i,_,hit⟩ := often 0
    have := paint_range wide (k i) (v i) (c i)
    dsimp only at hit
    split at this <;> omega
  subst e
  have tail : Eventually (fun i => k (i+1) = true) := by
    cases h : wide
    · exact forced h
    · refine ⟨N,fun i hi => ?_⟩
      have a := small (i+1) (by omega)
      cases eq : k (i+1)
      · simp [paint,h,eq] at a
      · exact eq
  have hit : Often (fun i => c i = some (v i)) := by
    intro j
    obtain ⟨i,hi,a⟩ := often j
    refine ⟨i,hi,?_⟩
    dsimp only [paint] at a
    split at a
    · contradiction
    · split at a <;> first | assumption | contradiction
  obtain ⟨M,ok⟩ := tail
  obtain ⟨j,hj,start⟩ := hit M
  have carry (i) (hi : j ≤ i) : c i = some (v j) := by
    induction hi with
    | refl => exact start
    | step h ih => exact steps _ (ok _ (Nat.le_trans hj h)) _ ih
  refine ⟨v j,(bounds j _ start).1,?_,j,fun i hi => (bounds i _ (carry i hi)).2⟩
  intro n
  obtain ⟨i,hi,hit'⟩ := hit (max n j)
  exact ⟨i,by omega,Option.some.inj (hit'.symm.trans (carry i (by omega)))⟩

end Index.Domain.Upper
