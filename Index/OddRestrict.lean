import Index.OddSplice
import Index.SectionWord

/-! Restricting replies at the greatest odd step. -/
namespace Index.Factor.Odd

variable {G D : Game} {t : Tree G} {b : Nat}

open HitGame.Section (colors same_pairs)

theorem parity_of_targets {π : Nat → Step G} {ρ : Nat → Step D}
    (hp : Parity π) (eq : ∀ i, target (π i) = target (ρ i)) : Parity ρ := by
  apply HitGame.Section.parity_of_tail hp 0
  intro i
  rw [Nat.zero_add,eq]

/- Extend a letter by a finite mask without requiring any lower
bound on the size of the original alphabet or state space. -/
private def masks (l : Nat) : Nat → Nat
  | 0 => l
  | n+1 => masks l n + masks l n

private def encode {l : Nat} (a : Fin l) : {n : Nat} → (Fin n → Bool) → Fin (masks l n)
  | 0, _ => a
  | n+1, f =>
    let z := encode a (fun i : Fin n => f i.succ)
    if f 0 then Fin.castAdd (masks l n) z else Fin.natAdd (masks l n) z

private def decode {l : Nat} : {n : Nat} → Fin (masks l n) → Fin l × (Fin n → Bool)
  | 0, z => (z,fun _ => false)
  | n+1, z =>
    let push (b : Bool) (x : Fin (masks l n)) :=
      let d := decode x
      (d.1,fun i => Fin.cases b d.2 i)
    Fin.addCases (motive := fun _ => Fin l × (Fin (n+1) → Bool)) (push true) (push false) z

private theorem decode_encode {l n : Nat} (a : Fin l) (f : Fin n → Bool) :
    decode (l := l) (n := n) (encode a f) = (a,f) := by
  induction n with
  | zero =>
    refine Prod.ext rfl ?_
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    have e : (fun i : Fin (n+1) => Fin.cases (f 0) (fun j => f j.succ) i) = f := by
      funext i
      cases i using Fin.cases <;> simp
    rw [encode,decode]
    dsimp only
    by_cases h : f 0 = true
    · erw [ite_eq_left h, Fin.addCases_left, ih]
      simpa [h] using e
    · erw [ite_eq_right h, Fin.addCases_right, ih]
      simpa [h] using e

private def read (G : Game) (z : Fin (masks (masks G.letters G.states) G.states)) :=
  let d := decode (l := masks G.letters G.states) (n := G.states) z
  let c := decode (l := G.letters) (n := G.states) d.1
  (c.1,fun i : Bool => if i then d.2 else c.2)

/-- At positive width, remove the greatest target. The two masks
at a node record membership in U at its two children. Every move
remains enabled exactly as before, and a listed reply is retained
precisely when its destination belongs to U.
Behavior at positions outside U need not be used. -/
def restricted (G : Game) : Game where
  letters := masks (masks G.letters G.states) G.states
  states := G.states
  moves := G.moves
  replies := G.replies
  colors := G.colors
  lo := G.lo
  width := G.width - 1
  enabled z := G.enabled (read G z).1
  source z := G.source (read G z).1
  dest z := G.dest (read G z).1
  listed z i a r :=
    let d := read G z
    let y := G.dest d.1 i a r
    G.listed d.1 i a r && d.2 y.1 y.2

noncomputable def tree (t : Tree G) (U : Pos G → Prop) : Tree (restricted G) := by
  classical
  exact fun v => encode (encode (t v) (fun i : Fin G.states => decide (U (v ++ [false],i))))
    (fun i : Fin G.states => decide (U (v ++ [true],i)))

variable {U : Pos G → Prop}

private theorem read_tree (t : Tree G) (U : Pos G → Prop) (v : Addr) :
    (read G (tree t U v)).1 = t v ∧
    ∀ d i, ((read G (tree t U v)).2 d i = true ↔ U (v ++ [d],i)) := by
  classical
  simp only [tree,read,decode_encode]
  refine ⟨trivial,fun d i => ?_⟩
  cases d <;> simp

def up (a : Offer (restricted G)) : Offer G :=
  (a.1,Fin.castLE (by change G.width-1+1 ≤ G.width+1; omega) a.2)

def down (a : Offer G) : Offer (restricted G) :=
  (a.1,⟨min a.2.val (G.width-1),by change _ < G.width-1+1; omega⟩)

def project (z : Step G) : Step (restricted G) := (z.1,down z.2.1,z.2.2)

theorem down_up (a : Offer (restricted G)) : down (up a) = a := by
  have h : a.2.val < G.width - 1 + 1 := a.2.isLt
  exact Prod.ext rfl (Fin.ext (Nat.min_eq_left (by omega : a.2.val ≤ G.width-1)))

theorem low_up (pos : 0 < G.width) (a : Offer (restricted G)) : ¬ Top (up a) := by
  have h : a.2.val < G.width - 1 + 1 := a.2.isLt
  change a.2.val ≠ G.width
  omega

theorem up_down {a : Offer G} (low : ¬Top a) : up (down a) = a := by
  unfold Top at low
  have h := a.2.isLt
  exact Prod.ext rfl (Fin.ext (Nat.min_eq_left (by omega : a.2.val ≤ G.width-1)))

theorem enabled_iff (x : Pos G) (a : Offer (restricted G)) :
    enabled (tree t U) x a ↔ enabled t x (up a) := by
  change G.enabled (read G (tree t U x.1)).1 x.2 a.1 = true ↔ G.enabled (t x.1) x.2 a.1 = true
  rw [(read_tree t U x.1).1]

theorem next_eq (x : Pos G) (a : Offer (restricted G)) (r : Reply G) :
    nextPos (tree t U) x a r = nextPos t x (up a) r := by
  simp only [nextPos,restricted,up,(read_tree t U x.1).1]

theorem listed_iff (x : Pos G) (a : Offer (restricted G)) (r : Reply G) :
    listed (tree t U) x a r ↔ listed t x (up a) r ∧ U (nextPos t x (up a) r) := by
  simp only [listed,nextPos,restricted,up,(read_tree t U x.1).1,
    Bool.and_eq_true,(read_tree t U x.1).2]

theorem pair_eq (x : Pos G) (a : Offer (restricted G)) (r : Reply G) :
    colors (tree t U) (x,a,r) = colors t (x,up a,r) := by
  simp only [colors,source,target,restricted,up,(read_tree t U x.1).1]
  rfl

theorem project_eq {z : Step G} (low : ¬Top z.2.1) :
    colors (tree t U) (project z) = colors t z := by
  unfold project
  rw [pair_eq,up_down low]

theorem project_target {z : Step G} (low : ¬Top z.2.1) :
    target (project z) = target z := by
  change G.lo + min z.2.1.2.val (G.width-1) = _
  unfold Top at low
  have h := z.2.1.2.isLt
  unfold target
  omega

abbrev losing (t : Tree G) (b : Nat) := fun x => ¬EveWins t x b

/-- A win in the lower restriction would give a full win. Through an
exiting reply, use a staying reply as a witness to safety of the exact
same pair word. The continuation starts at the actual exit destination. -/
theorem restricted_loss (pos : 0 < G.width) (odd : (G.lo + G.width) % 2 = 1)
    {x₀ : Pos G} (hx : losing t b x₀) :
    ¬EveWins (tree t (losing t b)) x₀ b := by
  let U := losing t b
  let u := tree t U
  rintro ⟨σ,good,par⟩
  let R := fun (w : History G) (x : Pos G) =>
    U x ∧ (∀ z ∈ w, ¬Top z.2.1) ∧ play u σ x₀ (w.map project) x ()
  apply hx
  apply splice odd R (.inl ⟨hx,by simp,.start⟩)
  · intro w x p
    obtain ⟨bad,low,q⟩ := p
    have eq : (w.map project).map (colors u) = w.map (colors t) := by
      rw [List.map_map]
      exact List.map_congr_left (fun z hz => project_eq (low z hz))
    obtain ⟨safe,a,en,off⟩ := good _ _ _ q
    have full := (enabled_iff x a).mp en
    refine ⟨same_pairs safe eq,up a,full,low_up pos a,fun r hr => ?_⟩
    have extend (s : Reply G) (hs : listed t x (up a) s)
        (inside : U (nextPos t x (up a) s)) :
        play u σ x₀ (w.map project ++ ([(x,a,s)] : History (restricted G)))
          (nextPos (G := G) t x (up a) s) () := by
      rw [← next_eq (U := U)]
      exact .extend q en off ((listed_iff x a s).mpr ⟨hs,inside⟩) trivial
    by_cases inside : U (nextPos t x (up a) r)
    · refine .inl ⟨inside,?_,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with h | h
        · exact low z h
        · obtain rfl := List.mem_singleton.mp h
          exact low_up pos a
      · simp only [List.map_append,List.map_singleton,project,down_up]
        exact extend r hr inside
    · obtain ⟨s,hs,stay⟩ := staying odd bad (up a) full
      have cert := (good _ _ _ (extend s hs stay)).1
      refine .inr ⟨same_pairs cert ?_,resettable (Classical.byContradiction inside)⟩
      rw [List.map_append,List.map_append,eq,List.map_singleton,List.map_singleton]
      exact congrArg (fun p => w.map (colors t) ++ [p]) (pair_eq (U := U) x a s)
  · intro π inf
    have lower : Infinite (play u σ x₀) (project ∘ π) := by
      intro n
      obtain ⟨x,_,_,q⟩ := inf n
      rw [← List.map_map]
      exact ⟨_,_,q⟩
    apply parity_of_targets (par _ lower)
    intro i
    obtain ⟨x,_,low,_⟩ := inf (i+1)
    exact project_target (low (π i) (by rw [pref_succ]; simp))

end Index.Factor.Odd
