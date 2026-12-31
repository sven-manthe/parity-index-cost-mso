import Cost.PilotAtoms
import Cost.PilotBoolean
import Cost.Embed

/-! A cardinality certificate assigns a budget to each subtree.
At each node, the budget must pay for its two children and its own mark. -/
namespace Cost.Computation
open Index Index.Factor Pilot Pilot.Games Pilot.Tree.Joint
open Cost.Prefix

namespace Cardinality

def aut {l : Nat} (hit : Fin l → Bool) (bound : Nat) : Aut l where
  states := bound + 1
  initial _ := true
  priority _ := 0
  delta a q u v := decide (u.val + v.val + (hit a).toNat ≤ q.val)

private def trunc (hit : Addr → Bool) (u : Addr) : Nat → List Addr
  | 0 => []
  | d+1 => (if hit u then [u] else []) ++
    trunc hit (u++[false]) d ++ trunc hit (u++[true]) d

private theorem covers (hit : Addr → Bool) (u w : Addr) (d : Nat)
    (len : w.length < d) (yes : hit (u++w) = true) : u++w ∈ trunc hit u d := by
  induction d generalizing u w with
  | zero => omega
  | succ d ih =>
    cases w with
    | nil => simp [trunc] at yes ⊢; simp [yes]
    | cons b w =>
      have lt : w.length < d := by simp at len; omega
      have g : (u++[b])++w ∈ trunc hit (u++[b]) d :=
        ih _ _ lt (by simpa [List.append_assoc] using yes)
      simp only [trunc,List.mem_append]
      cases b
      · exact Or.inl (Or.inr (by simpa [List.append_assoc] using g))
      · exact Or.inr (by simpa [List.append_assoc] using g)

private theorem trunc_le {hit : Addr → Bool} {q : Addr → Nat}
    (loc : ∀ u, q (u++[false]) + q (u++[true]) + (hit u).toNat ≤ q u)
    (u : Addr) (d : Nat) : (trunc hit u d).length ≤ q u := by
  induction d generalizing u with
  | zero => simp [trunc]
  | succ d ih =>
    have a := ih (u++[false])
    have b := ih (u++[true])
    have h := loc u
    cases hb : hit u <;> simp [trunc,hb] at h ⊢ <;> omega

private def below (xs : List Addr) (u : Addr) : Nat :=
  (xs.filter (fun v => decide (u <+: v))).length

private def here (xs : List Addr) (u : Addr) : Nat :=
  (xs.filter (fun v => decide (u = v))).length

private theorem below_partition (xs : List Addr) (u : Addr) :
    below xs (u++[false]) + below xs (u++[true]) + here xs u ≤ below xs u := by
  induction xs with
  | nil => simp [below,here]
  | cons v xs ih =>
    have le (d : Bool) (h : u++[d] <+: v) : u <+: v :=
      (List.prefix_append u [d]).trans h
    have nep (d : Bool) (h : u++[d] <+: v) : u ≠ v := by
      intro eq
      have len := h.length_le
      simp [← eq] at len
      omega
    have apart (a : u++[false] <+: v) (b : u++[true] <+: v) : False := by
      have ea := List.prefix_iff_eq_take.mp a
      have eb := List.prefix_iff_eq_take.mp b
      have eq : u++[false] = u++[true] := ea.trans (by simpa using eb.symm)
      have bits := (List.append_inj eq rfl).2
      simp at bits
    simp only [below,here] at ih
    by_cases a : u++[false] <+: v
    · simp [below,here,a,show ¬ u++[true] <+: v from apart a,nep false a,le false a]
      omega
    by_cases b : u++[true] <+: v
    · simp [below,here,a,b,nep true b,le true b]
      omega
    by_cases c : u = v
    · subst v
      simp [below,here,a,b]
      omega
    · by_cases d : u <+: v <;> simp [below,here,a,b,c,d]
      all_goals omega

theorem accepts {l : Nat} (hit : Fin l → Bool) (bound : Nat) (t : InputTree l) :
    (aut hit bound).accepts t ↔ ¬ AtLeast (bound+1) (fun u => hit (t u) = true) := by
  constructor
  · rintro ⟨q,⟨_,legal⟩,_⟩
    change Addr → Fin (bound+1) at q
    intro w
    obtain ⟨u,inj,yes⟩ := w
    let d := ((List.ofFn u).map List.length).foldr max 0 + 1
    have dgt (i : Fin (bound+1)) : (u i).length < d := by
      suffices ∀ xs : List Nat, ∀ a ∈ xs, a ≤ xs.foldr max 0 by
        exact Nat.lt_succ_of_le (this _ _ (List.mem_map.mpr ⟨u i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩))
      intro xs a ha
      induction xs with
      | nil => simp at ha
      | cons x xs ih =>
        rcases List.mem_cons.mp ha with rfl | hm
        · exact Nat.le_max_left ..
        · exact Nat.le_trans (ih hm) (Nat.le_max_right ..)
    let xs := trunc (hit ∘ t) [] d
    have len : xs.length ≤ (q []).val :=
      trunc_le (hit := hit ∘ t) (q := fun u => (q u).val)
        (fun u => of_decide_eq_true (legal u)) [] d
    have cov : (List.ofFn u) ⊆ xs := by
      intro v hv
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      simpa using covers (hit ∘ t) [] (u i) d (dgt i) (yes i)
    have nd : (List.ofFn u).Nodup := by
      apply List.nodup_iff_eq_of_getElem_eq.mpr
      intro j k hj hk eq
      rw [List.getElem_ofFn,List.getElem_ofFn] at eq
      exact congrArg Fin.val (inj _ _ eq)
    have long := nd.length_le_of_subset cov
    rw [List.length_ofFn] at long
    have qt := (q []).isLt
    omega
  · intro no
    obtain ⟨xs,len,cov⟩ := (Syntax.atMost_iff _ _).mpr no
    have fits (u : Addr) : below xs u < bound + 1 := by
      have h := List.length_filter_le (l := xs) (p := fun v => decide (u <+: v))
      exact Nat.lt_succ_of_le (Nat.le_trans h len)
    refine ⟨fun u => ⟨below xs u,fits u⟩,⟨rfl,?_⟩,fun _ => Reg.zero⟩
    intro u
    apply decide_eq_true
    change below xs (u++[false]) + below xs (u++[true]) + (hit (t u)).toNat ≤ below xs u
    have part := below_partition xs u
    have bit_le : (hit (t u)).toNat ≤ here xs u := by
      cases h : hit (t u)
      · exact Nat.zero_le _
      · apply List.length_pos_iff.mpr
        intro emp
        have mem : u ∈ xs.filter (fun v => decide (u = v)) :=
          List.mem_filter.mpr ⟨cov u h,by simp⟩
        rw [emp] at mem
        exact List.not_mem_nil mem
    omega

end Cardinality

variable {X : Type 1} {e : X → Store} {n : Nat} {k : X → Nat}

theorem Lang.small (h : Builds e n k) {i : ∀ x, Fin (k x)}
    (a : Builds e n (fun x => (i x).val)) {bound : X → Nat} (b : Builds e n bound) :
    Lang e n (fun x t => ¬ AtLeast (bound x+1) (fun u => t u (i x) = true)) := by
  let A x := Cardinality.aut (fun l => (letters (k x)).read l (i x)) (bound x)
  refine ⟨fun x => Table.write (A x),?_,?_⟩
  · apply writeVar A (Games.size (present h).lst) b.succ
    · intro Y d m p hp q v
      exact constant 1
    · intro Y d m p hp q v
      exact constant 0
    · intro Y d m p hp l q u v wl wq wu wv
      exact ((wu.add wv).add (bitTest (hp h) (hp a) wl)).le wq
  · intro x t
    rw [← Table.accepts_iff,Table.read_write]
    exact Cardinality.accepts ..

theorem Lang.singleton (h : Builds e n k) {i : ∀ x, Fin (k x)}
    (a : Builds e n (fun x => (i x).val)) :
    Lang e n (fun x t => ∃ v, ∀ u, t u (i x) = true ↔ u = v) := by
  apply ((Lang.small h a (constant 1)).and (Lang.empty h a).neg).congr
  intro x t
  constructor
  · rintro ⟨few,notEmpty⟩
    have witness : ∃ v, t v (i x) = true := by
      apply Classical.byContradiction
      intro no
      exact notEmpty (fun u => Bool.eq_false_iff.mpr (fun yes => no ⟨u,yes⟩))
    obtain ⟨v,hv⟩ := witness
    refine ⟨v,fun u => ⟨?_,fun eq => eq ▸ hv⟩⟩
    intro hu
    apply Classical.byContradiction
    intro ne
    let w : Fin 2 → Addr := Fin.cases u (fun _ => v)
    apply few
    refine ⟨w,?_,?_⟩
    · intro j k eq
      have all (r : Fin 2) : r = 0 ∨ r = 1 := by omega
      rcases all j with rfl | rfl <;> rcases all k with rfl | rfl
      · rfl
      · exact (ne eq).elim
      · exact (ne eq.symm).elim
      · rfl
    · intro j
      cases j using Fin.cases
      · exact hu
      · exact hv
  · rintro ⟨v,hv⟩
    refine ⟨?_,fun e => Bool.noConfusion ((e v).symm.trans ((hv v).mpr rfl))⟩
    rintro ⟨w,inj,marked⟩
    have eq := inj 0 1 (((hv _).mp (marked 0)).trans ((hv _).mp (marked 1)).symm)
    exact (by decide : (0 : Fin 2) ≠ 1) eq

end Cost.Computation
