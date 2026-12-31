import Cost.RouteOpen
import Index.Automaton

namespace Cost.Routing
open Index Index.Round Index.Selection Index.Selection.Arena

/-- M(w,t), including the empty list and the empty even palette. -/
def slots : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 1
  | w+1, t+1 => slots (w+1) t + slots w (t+1) + slots w (t+1)
termination_by w t => (t,w)

theorem slots_pos (w t : Nat) : 0 < slots (w+1) t := by
  induction t with
  | zero => rw [slots]; decide
  | succ t ih => rw [slots]; omega

theorem single (w : Nat) : slots w 1 = 2^w-1 := by
  induction w with
  | zero => simp [slots]
  | succ w ih =>
    rw [slots,slots,ih,Nat.pow_succ]
    have := Nat.pow_pos (n := w) (show 0 < 2 by omega)
    omega

def margin (w t h : Nat) := (w+t-1)*2*h

namespace Data
variable {α : Type} (A : Data α)

theorem selector (w t : Nat) :
    ∃ M, A.num.Valid w (slots w t) (margin w t A.num.h) M ∧
      A.Handles M w t (margin w t A.num.h) := by
  induction t generalizing w with
  | zero =>
    cases w with
    | zero =>
      refine ⟨fun _ _ => ⟨fun _ => 0,id⟩,?_,?_⟩
      · intro p C hw
        refine ⟨fun _ => Nat.zero_le _,fun x hx => ?_,fun x y hx => ?_,
          fun x hx => (width_zero hw x hx).elim,fun x hx => (width_zero hw x hx).elim,
          fun x hx => (width_zero hw x hx).elim,fun x hx => ?_⟩ <;> exact (Nat.lt_irrefl 0 hx).elim
      · exact fun _ _ c hc => False.elim (Nat.not_lt_zero c hc)
    | succ w =>
      rw [slots]
      exact ⟨fun _ C => A.num.simple C,fun _ C _ => A.num.simple_good C _,
        fun _ _ c hc => False.elim (Nat.not_lt_zero c hc)⟩
  | succ s lower =>
    induction w with
    | zero =>
      refine ⟨fun _ _ => ⟨fun _ => 0,id⟩,?_,?_⟩
      · intro p C hw
        refine ⟨fun _ => Nat.zero_le _,fun x hx => ?_,fun x y hx => ?_,
          fun x hx => (width_zero hw x hx).elim,fun x hx => (width_zero hw x hx).elim,
          fun x hx => (width_zero hw x hx).elim,fun x hx => ?_⟩ <;> exact (Nat.lt_irrefl 0 hx).elim
      · intro z N p C tr
        exact (width_zero (tr.size N (Nat.le_refl _)) _ (tr.input N (Nat.le_refl _))).elim
    | succ w right =>
      obtain ⟨L,lv,lh⟩ := lower (w+1)
      obtain ⟨R,rv,rh⟩ := right
      let u := margin (w+1) s A.num.h
      let v := u + A.num.h
      have eq : margin w (s+1) A.num.h = u := by unfold u margin; rw [show w + (s+1) = w+1+s by omega]
      rw [eq] at rv rh
      have grow : margin (w+1) (s+1) A.num.h = v + A.num.h := by
        unfold v u margin
        rw [show (w+1+(s+1)-1)*2 = (w+1+s-1)*2+1+1 by omega,Nat.succ_mul,Nat.succ_mul]
      have pos := slots_pos w s
      have both := closed_valid (s := s) lv rv pos (Nat.le_add_right _ A.num.h)
      have main : A.Closed (A.closed s v (slots (w+1) s) L R) (w+1) s v := closed_handles lv rv pos lh rh
      let n := slots (w+1) s + slots w (s+1)
      have hn : 0 < n := Nat.lt_of_lt_of_le pos (Nat.le_add_right ..)
      have rv' : A.num.Valid w (slots w (s+1)) v R :=
        fun p C hw => (rv p C hw).weaken (Nat.le_refl _) (Nat.le_add_right ..)
      have rh' : A.Handles R w (s+1) v :=
        fun tr safe => rh tr (safe.relax (Nat.le_add_right ..))
      rw [slots,grow]
      refine ⟨_,?_,fresh_handles both rv' hn main rh'⟩
      exact (A.cut_valid (s := s)).mp (fresh_valid
        (A.cut_valid.mpr both) (A.cut_valid.mpr rv') hn (Nat.le_add_right ..) (Nat.le_add_right ..))


variable {A} {z : A.Path} {M : Machine α} {w t v N : Nat}
  {p : Nat → Pool α} {C : Nat → Batch α}

theorem Track.tail (tr : Track z M w t N p C) {j : Nat} (le : N ≤ j) :
    Track z M w t j p C :=
  ⟨fun i hi => tr.size i (Nat.le_trans le hi),fun i hi => tr.finite i (Nat.le_trans le hi),
   fun i hi => tr.legal i (Nat.le_trans le hi),fun i hi => tr.input i (Nat.le_trans le hi),
   fun i hi => tr.evolve i (Nat.le_trans le hi),fun i hi => tr.follow i (Nat.le_trans le hi)⟩

theorem Handles.settles (handles : A.Handles M w t v) (tr : Track z M w t N p C)
    (safe : z.Safe v) (c : Nat) (lt : c < t)
    (event : Eventually fun i => A.pr (z.incoming i) ≤ 2*c) : z.settles c := by
  obtain ⟨j,h⟩ := event
  exact handles (tr.tail (Nat.le_max_left N j)) safe c lt (fun i hi => h i (by omega))

theorem Handles.odd (handles : A.Handles M w t v) (tr : Track z M w t N p C)
    (safe : z.Safe v) (palette : ∀ i, A.pr (z.incoming i) < 2*t) :
    ¬ MaxEven (fun i => A.pr (z.incoming i)) := by
  rintro ⟨e,ev,freq,evnt⟩
  have fit : e < 2*t := by
    obtain ⟨i,_,hit⟩ := freq 0
    exact hit ▸ palette i
  obtain ⟨k,late⟩ := handles.settles tr safe (e/2) (by omega)
    (by rwa [show 2*(e/2) = e by omega])
  obtain ⟨i,hi,hit⟩ := freq k
  have lt := (late i hi).1
  change A.pr (z.incoming i) = e at hit
  omega

end Data
end Cost.Routing
