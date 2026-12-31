import Cost.DomainImagePieces

/-! Local call correctness, including the test on the all-stop tree. -/
namespace Index.Domain.Encoding.Image
open Factor
variable {l k n : Nat} {M : Map k l} {A : Aut k}
  {p : Piece l A.states} {q : A.Q}

theorem stop_iff (M : Map k l) (z : Fin k) (S : Fixed l) :
    stop M z = some S ↔ M.stop = some (z,S) := by
  unfold stop
  cases M.stop with
  | none => simp
  | some x => obtain ⟨a,t⟩ := x; by_cases eq : z = a <;> simp [eq,Ne.symm]

theorem unjoin {F : Frame l} {x : Bool → State l A} (h : Valid M A (fork F x) p) :
    ∃ r, (∀ d, Valid M A (x d) (r d)) ∧ p = join F r := by
  obtain ⟨s,ok,rfl⟩ := unwrap h
  obtain ⟨a,b,left,right,rfl⟩ := unpair ok
  obtain ⟨r,hr,rfl⟩ := unwrap left
  obtain ⟨t,ht,rfl⟩ := unwrap right
  let f (d : Bool) := if (d != F.swap) then t else r
  refine ⟨f,?_,?_⟩
  · intro d
    cases e : F.swap <;> cases d <;> simp [f,e] at hr ht ⊢ <;> assumption
  · cases e : F.swap <;> simp [join,f,e]

theorem change_undo (p : Piece l n) (c : Cmd l n) :
    changeRoot (root p) (changeRoot c p) = p := by
  funext u; cases u <;> rfl

theorem call_read (ok : Valid M A (.call q) p) :
    ∃ m : Move A, enabled M A q m ∧
      Valid M A (unroll M A m) (changeRoot (unroll M A m) p) := by
  have step := ok.2 1 [] (by decide)
  have e : (p []).2 = .call q := ok.1
  rw [e] at step
  obtain ⟨m,hm,h⟩ := (call_iff ..).mp step
  refine ⟨m,hm,rfl,?_⟩
  intro n u lt
  cases u with
  | nil =>
    change Step M A (unroll M A m) (p []).1 (p [false]).2 (p [true]).2
    cases eq : unroll M A m <;> rw [eq] at h
    · contradiction
    · exact h
    · exact h
  | cons d u => exact ok.2 n _ lt

theorem call_cases (ok : Valid M A (.call q) p) :
    (∃ z S, stop M z = some S ∧ (fromState A q).accepts (fun _ => z) ∧
      p = changeRoot (.call q) (fixed S)) ∨
    (∃ a, ∃ x : Bool → A.Q, ∃ r, stop M a = none ∧ A.delta a q (x false) (x true) ∧
      (∀ d, Valid M A (.call (x d)) (r d)) ∧ p = expand M q a r) := by
  obtain ⟨m,yes,h⟩ := call_read ok
  have recover := change_undo p (unroll M A m)
  rw [ok.1] at recover
  cases st : stop M m.1 with
  | none =>
    simp only [enabled,unroll,st] at yes h recover
    obtain ⟨r,valid,e⟩ := unjoin h
    rw [e] at recover
    exact .inr ⟨m.1,m.2,r,st,yes,valid,by rw [expand,st]; exact recover.symm⟩
  | some S =>
    simp only [enabled,unroll,st] at yes h recover
    rw [fixed_unique h] at recover
    exact .inl ⟨m.1,S,st,(padTest_iff ..).mp yes,recover.symm⟩

theorem pair_safe {r : Piece l A.states} {h : Nat} (a : Fin l)
    (x : Safe M A p h) (y : Safe M A r h) : Safe M A (pair a p r) (h+1) := by
  rintro (_|⟨_|_,u⟩) lt
  · exact decide_eq_true ⟨rfl,rfl,rfl⟩
  · exact x u (Nat.lt_of_succ_lt_succ lt)
  · exact y u (Nat.lt_of_succ_lt_succ lt)

theorem wrap_safe {h : Nat} (s : Stem l) (ok : Safe M A p h) : Safe M A (wrap s p) h := by
  induction s with
  | nil => exact ok
  | cons L s ih =>
    rw [wrap]
    have big := Nat.le_succ h
    split
    · exact fun u hu => pair_safe L.label (fixed_safe M A L.side _) ih u (Nat.lt_of_lt_of_le hu big)
    · exact fun u hu => pair_safe L.label ih (fixed_safe M A L.side _) u (Nat.lt_of_lt_of_le hu big)

theorem join_safe (F : Frame l) {r : Bool → Piece l A.states} {h : Nat}
    (ok : ∀ d, Safe M A (r d) h) : Safe M A (join F r) (h+1) :=
  wrap_safe _ (pair_safe _ (wrap_safe _ (ok _)) (wrap_safe _ (ok _)))

private theorem call_safe {m : Move A} {h : Nat} (yes : enabled M A q m)
    (e : root p = unroll M A m) (ok : Safe M A p (h+1)) :
    Safe M A (changeRoot (.call q) p) (h+1) := by
  intro u lt
  cases u with
  | nil =>
    have step := ok [] (by simp)
    change Step M A (root p) (p []).1 (p [false]).2 (p [true]).2 at step
    rw [e] at step
    refine (call_iff ..).mpr ⟨m,yes,?_⟩
    change opens (unroll M A m) (p []).1 (p [false]).2 (p [true]).2
    have noncall (c : Cmd l A.states) (s : Stem l) (ne : ∀ q, c ≠ .call q) :
        ∀ q, stem s c ≠ .call q := by
      cases s with
      | nil => exact ne
      | cons L s => cases h : L.dir <;> simp [stem,layer,h]
    have no : ∀ q, unroll M A m ≠ .call q := by
      unfold unroll
      cases stop M m.1
      · exact noncall _ _ (by simp)
      · simp [beginAt]
    cases eq : unroll M A m <;> rw [eq] at step
    · exact (no _ eq).elim
    · exact step
    · exact step
  | cons d u => exact ok _ lt

abbrev Family (l n : Nat) := Addr → Piece l n

def Aligned (M : Map k l) (s : InputTree k) (ρ : Addr → Fin n) (r : Family l n) :=
  ∀ u, r u = expand M (ρ u) (s u) (fun d => r (u++[d]))

variable {s : InputTree k} {ρ : A.Assignment} {r : Family l A.states}

theorem aligned_root (e : Aligned M s ρ r) (u : Addr) : root (r u) = .call (ρ u) := by
  rw [e u]; rfl

theorem aligned_expands (e : Aligned M s ρ r) (pad : M.Padded s) :
    M.Expands s (tree (wrap M.access (r []))) := by
  refine ⟨pad,fun a => tree (r a),tree_wrap _ _,fun u => ?_⟩
  exact (congrArg tree (e u)).trans (tree_expand ..)

theorem padded_tail (pad : M.Padded s) {a : Addr} {S : Fixed l} (h : stop M (s a) = some S) :
    ∀ v, s (a++v) = s a := by
  intro v
  induction v using Labeling.snocInd with
  | nil => simp
  | snoc v d ih =>
    rw [← List.append_assoc]
    exact pad _ _ ((stop_iff ..).mp h) _ d ih

theorem valid (e : Aligned M s ρ r) (ok : A.Accepting s ρ) (pad : M.Padded s) :
    ∀ h u, Safe M A (r u) h := by
  intro h
  induction h with
  | zero => intro u v lt; omega
  | succ h ih =>
    intro u
    rw [e u,expand]
    let m : Move A := (s u,fun d => ρ (u++[d]))
    have en : enabled M A (ρ u) m := by
      unfold enabled
      cases st : stop M m.1 with
      | none => exact ok.1.2 u
      | some S =>
        have a := subtree A ok u
        rw [funext (padded_tail pad st)] at a
        exact (padTest_iff ..).mpr ⟨_,a⟩
    apply call_safe en
    · unfold unroll
      simp only [m]
      cases stop M (s u)
      · rw [root_join]; simp only [aligned_root e]
      · rfl
    · cases stop M (s u)
      · exact join_safe _ (fun d => ih _)
      · exact fixed_safe M A _ _

end Index.Domain.Encoding.Image
