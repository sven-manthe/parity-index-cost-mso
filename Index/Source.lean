import Index.Automaton
import Index.FixedCap

/-! The whole-transition factor game of a nondeterministic binary automaton. -/
namespace Index.Aut
open Factor

variable {l : Nat} (A : Aut l)

private def moveLeft (m : Fin (A.states * A.states)) : A.Q :=
  ⟨m.val % A.states, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h
    simpa [h] using m.isLt))⟩

private def moveRight (m : Fin (A.states * A.states)) : A.Q :=
  ⟨m.val / A.states, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by
    intro h
    simpa [h] using m.isLt))).2 m.isLt⟩

private def encode (a b : A.Q) : Fin (A.states * A.states) :=
  ⟨A.states * b.val + a.val, by
    calc
      _ < A.states * b.val + A.states := Nat.add_lt_add_left a.isLt _
      _ = A.states * (b.val + 1) := by rw [Nat.mul_succ]
      _ ≤ A.states * A.states := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt b.isLt)⟩

@[simp] private theorem left_encode (a b : A.Q) : A.moveLeft (A.encode a b) = a := by
  apply Fin.ext
  exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt a.isLt)

@[simp] private theorem right_encode (a b : A.Q) : A.moveRight (A.encode a b) = b := by
  apply Fin.ext
  rw [moveRight, encode]
  change (A.states * b.val + a.val) / A.states = b.val
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt a.isLt), Nat.div_eq_of_lt a.isLt, Nat.add_zero]

private def palette : List Nat := 0 :: (List.finRange A.states).map A.priority

private def paletteMax : Nat := A.palette.max (by simp [palette])

private theorem priority_lt (q : A.Q) : A.priority q < A.paletteMax + 1 :=
  Nat.lt_succ_of_le (List.le_max_of_mem (by
    simp [palette]))

def game (lo w : Nat) : Game where
  letters := l
  states := A.states
  moves := A.states * A.states
  replies := 2
  colors := A.paletteMax + 1
  lo := lo
  width := w
  enabled c q m := A.delta c q (A.moveLeft m) (A.moveRight m)
  source _ q _ := ⟨A.priority q, A.priority_lt q⟩
  listed _ _ _ _ := true
  dest _ _ m r := if r.val = 0 then (false,A.moveLeft m) else (true,A.moveRight m)

private def dirReply (d : Bool) : Fin 2 := if d then 1 else 0

theorem binary (lo w : Nat) (t : InputTree l) : Binary (G := A.game lo w) t := by
  intro p a _ d
  refine ⟨dirReply d, rfl, ?_, ?_⟩
  · cases d <;> rfl
  · intro s _ eq
    apply Fin.ext
    have hs := s.isLt
    change s.val < 2 at hs
    change s.val = (dirReply d).val
    cases d
    · change s.val = 0
      by_cases hn : s.val = 0
      · exact hn
      · simp [Word.direction, game, hn] at eq
    · change s.val = 1
      by_cases hz : s.val = 0
      · simp [Word.direction, game, hz] at eq
      · omega

theorem of_win {lo w h : Nat} {t : InputTree l} {q : A.Q}
    (init : A.initial q) (win : EveWins (G := A.game lo w) t ([],q) h) :
    A.accepts t := by
  obtain ⟨L, v⟩ := Labeling.of_win (A.binary lo w t) win
  refine ⟨L.state, ⟨?_, ?_⟩, ?_⟩
  · rw [v.root]
    exact init
  · intro u
    have pair (d : Bool) := congrArg Prod.snd (v.next u d)
    have addr (d : Bool) := congrArg Prod.fst (v.next u d)
    have left : A.moveLeft (L.offer u).1 = L.state (u ++ [false]) := by
      have hh := addr false
      change u ++ [(if (L.reply u false).val = 0 then (false,A.moveLeft (L.offer u).1)
        else (true,A.moveRight (L.offer u).1)).1] = u ++ [false] at hh
      have hs : (L.reply u false).val = 0 := by split at hh <;> simp_all
      simpa [nextPos, game, hs, Labeling.edge, Labeling.pos] using pair false
    have right : A.moveRight (L.offer u).1 = L.state (u ++ [true]) := by
      have hh := addr true
      change u ++ [(if (L.reply u true).val = 0 then (false,A.moveLeft (L.offer u).1)
        else (true,A.moveRight (L.offer u).1)).1] = u ++ [true] at hh
      have hs : (L.reply u true).val ≠ 0 := by split at hh <;> simp_all
      simpa [nextPos, game, hs, Labeling.edge, Labeling.pos] using pair true
    have en := v.enabledAt u
    change A.delta (t u) (L.state u) (A.moveLeft (L.offer u).1) (A.moveRight (L.offer u).1) = true at en
    simpa only [left, right] using en
  · intro δ
    exact Labeling.source_accepts v δ

theorem win_of_runs (B : Aut l) {lo w : Nat} {t : InputTree l} {q : A.Q}
    {α : A.Assignment} {β : B.Assignment}
    (acceptA : A.Accepting t α) (acceptB : B.Accepting t β)
    (bounds : B.inside lo w) (root : α [] = q)
    (pump : ∀ {G : Factor.Game} {s : Factor.Tree G} {v : Factor.History G},
      (∀ i (hi : i < v.length), v[i].1.1 = (v.map (Factor.Word.direction s)).take i) →
      (∀ z ∈ v, Factor.source s z = A.priority (α z.1.1)) →
      (∀ z ∈ v, Factor.target z = B.priority (β z.1.1)) →
      Factor.Safe s (A.states * B.states) v) :
    EveWins (G := A.game lo w) t ([],q) (A.states * B.states) := by
  let L : Labeling (A.game lo w) :=
    { state := α
      offer := fun u => (A.encode (α (u ++ [false])) (α (u ++ [true])),
        ⟨B.priority (β u) - lo, by change _ < w + 1; have := (bounds (β u)).2; omega⟩)
      reply := fun _ => dirReply }
  have dir (a : Addr) (d : Bool) : Word.direction t (L.edge a d) = d := by
    cases d <;> rfl
  have src (a : Addr) (d : Bool) : Factor.source t (L.edge a d) = A.priority (α a) := rfl
  have tgt (a : Addr) (d : Bool) : Factor.target (L.edge a d) = B.priority (β a) := by
    change lo + (B.priority (β a) - lo) = _
    have := (bounds (β a)).1
    omega
  have pastDirs (a : Addr) : (L.past a).map (Word.direction t) = a := by
    induction a using Labeling.snocInd with
    | nil => rfl
    | snoc a d ih => simp [L.child, List.map_append, dir, ih]
  refine Labeling.wins (A.binary lo w t) (L := L) ⟨root, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    change A.delta (t a) (α a)
      (A.moveLeft (A.encode (α (a ++ [false])) (α (a ++ [true]))))
      (A.moveRight (A.encode (α (a ++ [false])) (α (a ++ [true])))) = true
    simpa using acceptA.1.2 a
  · intros
    rfl
  · intro a d
    cases d
    · change (a ++ [false],A.moveLeft (A.encode (α (a ++ [false])) (α (a ++ [true])))) = _
      rw [left_encode]
      rfl
    · change (a ++ [true],A.moveRight (A.encode (α (a ++ [false])) (α (a ++ [true])))) = _
      rw [right_encode]
      rfl
  · intro a
    apply pump
    · induction a using Labeling.snocInd with
      | nil => simp [Labeling.past, Labeling.rev]
      | snoc a d ih =>
        intro i hi
        simp only [L.child] at hi ⊢
        rw [List.map_append]
        by_cases k : i < (L.past a).length
        · rw [List.getElem_append_left k, List.take_append_of_le_length (by simpa using Nat.le_of_lt k)]
          exact ih i k
        · have ke : i = (L.past a).length := by simp at hi; omega
          subst i
          rw [List.getElem_append_right (Nat.le_refl _), List.take_append_of_le_length (by simp)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          have len : (L.past a).length = a.length := by simpa using congrArg List.length (pastDirs a)
          rw [pastDirs a, len, List.take_length]
          rfl
    · induction a using Labeling.snocInd with
      | nil => simp [Labeling.past, Labeling.rev]
      | snoc a d ih =>
        intro z hz
        rw [L.child, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact ih z hz
        · exact src a d
    · induction a using Labeling.snocInd with
      | nil => simp [Labeling.past, Labeling.rev]
      | snoc a d ih =>
        intro z hz
        rw [L.child, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact ih z hz
        · exact tgt a d
  · intro δ
    have eq (i : Nat) : Factor.target (L.ray δ i) = B.priority (β (Odd.pref δ i)) :=
      tgt _ _
    simpa only [Factor.Parity, eq] using! acceptB.2 δ

end Index.Aut
